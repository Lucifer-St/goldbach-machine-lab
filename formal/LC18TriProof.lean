import TMKernel
import Mathlib.Data.Fin.VecNotation

/-
Modified in Goldbach Machine Lab. The ascending test, boundary wiring
and the table used here are specific to this adaptation.
-/

/-
Ascending divider with independent labels for each state. Based on the
local trial invariants lc18inv6.md, lc18inv6check.py and SAT search
lc18trifit.py / lc18trislide.py. The concrete c=0 table is item 3 (zero
based) in the locked lc18triproof.json. The ancestral arithmetic is
credited to Teruhashisama with Gemini-neon assistance in Google DeepMind
Cryptids. The boundary program follows the local #9250 work, based on
CGandGameEngineLearner/goldbach-proofs discussion #9250, comment 20562665.
The half-tape lemmas below generalize TMKernel. See TMKernel for provenance.
Copyright (c) 2026 Google LLC. Released under the Apache License, Version 2.0.
This is a 19-state control and a generic conditional interface.
-/

namespace LC18TriProof
open Turing (Dir)
open TMKernel (Machine Cfg Half Tape FlatMove FlatMachine FlatCfg
  step iter nSteps step_one nSteps_bind_eq readBit symbol direction shift
  leftTape B0 B0_cons_zero ones ones_zero ones_succ ones_succ' ones_add
  zeros zeros_zero zeros_succ zeros_succ_right zeros_add mk'_cons mkL_cons
  look look_move look_write bit_symbol bit_zero bit_one nth_ones nth_blank pair_right)

variable {z : ℕ} [NeZero z]

def flatAction (table : FlatMachine z) (q : Fin z) (b : Bool) : Option (FlatMove z) :=
  if b then (table q).2 else (table q).1

def liftMove : FlatMove z → Fin 2 × Dir × Fin z
  | (b,r,q) => (symbol b, direction r, q)

def liftMachine (table : FlatMachine z) : Machine z 2 := ⟨fun q a => (flatAction table q (readBit a)).map liftMove⟩

def flatWrite (t : ℤ → Bool) : FlatMove z → FlatCfg z
  | (b,r,q) => (q, fun i => let j := i + shift r; if j = 0 then b else t j)

def flatStep (table : FlatMachine z) (c : FlatCfg z) : Option (FlatCfg z) :=
  (flatAction table c.1 (c.2 0)).map (flatWrite c.2)


variable {M : Machine z 2}

omit [NeZero z] in
theorem stepR {q q' : Fin z} {a b : Fin 2}
    (h : M.transition q a = some (b, .right, q'))
    (L R : Half) :
    step M ⟨q, ⟨a, L, R⟩⟩ = some ⟨q', Tape.mk' (L.cons b) R⟩ := by
  simp only [step, h, Option.map_some]; rfl

omit [NeZero z] in
theorem stepL {q q' : Fin z} {a b : Fin 2}
    (h : M.transition q a = some (b, .left, q'))
    (L R : Half) :
    step M ⟨q, ⟨a, L, R⟩⟩ = some ⟨q', leftTape L (R.cons b)⟩ := by
  simp only [step, h, Option.map_some]; rfl

def Reach (M : Machine z 2) (c₁ c₂ : Cfg z 2) : Prop :=
  ∃ s : ℕ, nSteps M s c₁ = some c₂

def ReachPos (M : Machine z 2) (c₁ c₂ : Cfg z 2) : Prop :=
  ∃ s : ℕ, 1 ≤ s ∧ nSteps M s c₁ = some c₂

theorem reach_refl (c : Cfg z 2) : Reach M c c := ⟨0, rfl⟩

theorem reach_one {c₁ c₂ : Cfg z 2} (h : step M c₁ = some c₂) :
    Reach M c₁ c₂ :=
  ⟨1, step_one h⟩

theorem reachPos_one {c₁ c₂ : Cfg z 2} (h : step M c₁ = some c₂) :
    ReachPos M c₁ c₂ :=
  ⟨1, le_rfl, step_one h⟩

theorem reach_trans {c₁ c₂ c₃ : Cfg z 2} (h₁ : Reach M c₁ c₂) (h₂ : Reach M c₂ c₃) :
    Reach M c₁ c₃ := by
  obtain ⟨s₁, hs₁⟩ := h₁
  obtain ⟨s₂, hs₂⟩ := h₂
  exact ⟨s₁ + s₂, nSteps_bind_eq hs₁ hs₂⟩

theorem reachPos_trans {c₁ c₂ c₃ : Cfg z 2} (h₁ : ReachPos M c₁ c₂) (h₂ : ReachPos M c₂ c₃) :
    ReachPos M c₁ c₃ := by
  obtain ⟨s₁, hs₁p, hs₁⟩ := h₁
  obtain ⟨s₂, _, hs₂⟩ := h₂
  exact ⟨s₁ + s₂, by omega, nSteps_bind_eq hs₁ hs₂⟩

theorem reachPos_trans_reach {c₁ c₂ c₃ : Cfg z 2}
    (h₁ : ReachPos M c₁ c₂) (h₂ : Reach M c₂ c₃) : ReachPos M c₁ c₃ := by
  obtain ⟨s₁, hs₁p, hs₁⟩ := h₁
  obtain ⟨s₂, hs₂⟩ := h₂
  exact ⟨s₁ + s₂, by omega, nSteps_bind_eq hs₁ hs₂⟩

theorem reachPos_to_reach {c₁ c₂ : Cfg z 2} (h : ReachPos M c₁ c₂) : Reach M c₁ c₂ := by
  obtain ⟨s, _, hs⟩ := h
  exact ⟨s, hs⟩


def toFlat (c : Cfg z 2) : FlatCfg z :=
  (c.state, fun i => readBit (look c.tape i))

omit [NeZero z] in
theorem step_toFlat (table : FlatMachine z) (c : Cfg z 2) :
    (step (liftMachine table) c).map toFlat = flatStep table (toFlat c) := by
  rcases c with ⟨q,t⟩
  change (((flatAction table q (readBit t.head)).map liftMove).map
      (fun (a,d,q') => (⟨q', (t.write a).move d⟩ : Cfg z 2))).map toFlat =
    (flatAction table q (readBit t.head)).map (flatWrite (fun i => readBit (look t i)))
  cases h : flatAction table q (readBit t.head) with
  | none => rfl
  | some mv =>
    rcases mv with ⟨b,r,q'⟩
    change some (toFlat ⟨q', (t.write (symbol b)).move (direction r)⟩) =
      some (q', fun i => if i+shift r = 0 then b else readBit (look t (i+shift r)))
    apply congrArg some
    apply Prod.ext
    · rfl
    · funext i
      change readBit (look ((t.write (symbol b)).move (direction r)) i) = _
      rw [look_move, look_write]
      by_cases hz : i+shift r = 0 <;> simp [hz, bit_symbol]

theorem run_toFlat (table : FlatMachine z) (c : Cfg z 2) (n : ℕ) :
    (nSteps (liftMachine table) n c).map toFlat = iter (flatStep table) (toFlat c) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change ((nSteps (liftMachine table) n c).bind (step (liftMachine table))).map toFlat =
      (iter (flatStep table) (toFlat c) n).bind (flatStep table)
    rw [← ih]
    cases h : nSteps (liftMachine table) n c with
    | none => rfl
    | some s => exact step_toFlat table s


theorem scanL11 {q : Fin z} (h : M.transition q 1 = some (1, .left, q))
    (k : ℕ) (L R : Half) :
    Reach M ⟨q, leftTape (ones k L) R⟩ ⟨q, leftTape L (ones k R)⟩ := by
  induction k generalizing R with
  | zero => exact reach_refl _
  | succ k ih =>
    rw [ones_succ, mkL_cons, ones_succ']
    exact reach_trans (reach_one (stepL h _ _)) (ih (R.cons 1))


theorem scanR11 {q : Fin z} (h : M.transition q 1 = some (1, .right, q))
    (k : ℕ) (L R : Half) :
    Reach M ⟨q, Tape.mk' L (ones k R)⟩ ⟨q, Tape.mk' (ones k L) R⟩ := by
  induction k generalizing L with
  | zero => exact reach_refl _
  | succ k ih =>
    rw [ones_succ, mk'_cons, ones_succ']
    exact reach_trans (reach_one (stepR h _ _)) (ih (L.cons 1))




theorem scanR01 {q : Fin z} (h : M.transition q 0 = some (1,.right,q))
    (n : ℕ) (L R : Half) :
    Reach M ⟨q,Tape.mk' L (zeros n R)⟩ ⟨q,Tape.mk' (ones n L) R⟩ := by
  induction n generalizing L with
  | zero => exact reach_refl _
  | succ n ih =>
    rw [zeros_succ,mk'_cons,ones_succ']
    exact reach_trans (reach_one (stepR h _ _)) (ih _)

theorem scanL10 {q : Fin z} (h : M.transition q 1 = some (0,.left,q))
    (n : ℕ) (L R : Half) :
    Reach M ⟨q,leftTape (ones n L) R⟩ ⟨q,leftTape L (zeros n R)⟩ := by
  induction n generalizing R with
  | zero => exact reach_refl _
  | succ n ih =>
    rw [ones_succ,mkL_cons,zeros_succ_right]
    exact reach_trans (reach_one (stepL h _ _)) (ih _)

/-- No injectivity condition. Unused roles may coincide. -/
structure Roles (z : ℕ) where
  A : Fin z
  B : Fin z
  C : Fin z
  D : Fin z
  E : Fin z
  F : Fin z
  G : Fin z
  H : Fin z
  I : Fin z
  J : Fin z
  K : Fin z
  L : Fin z
  M : Fin z
  N : Fin z
  O : Fin z
  P : Fin z
  Q : Fin z
  R : Fin z
  S : Fin z

structure Body (r : Roles z) (M : Machine z 2) : Prop where
  l1 : M.transition r.L 1 = some (0,.right,r.C)
  c1 : M.transition r.C 1 = some (1,.right,r.B)
  b1 : M.transition r.B 1 = some (1,.right,r.D)
  d0 : M.transition r.D 0 = some (0,.right,r.L)
  d1 : M.transition r.D 1 = some (1,.left,r.F)
  f1 : M.transition r.F 1 = some (0,.left,r.G)
  g1 : M.transition r.G 1 = some (1,.left,r.G)
  g0 : M.transition r.G 0 = some (1,.left,r.H)
  h1 : M.transition r.H 1 = some (1,.left,r.H)
  h0 : M.transition r.H 0 = some (0,.right,r.J)
  j1 : M.transition r.J 1 = some (0,.right,r.I)
  j0 : M.transition r.J 0 = some (0,.left,r.H)
  i1 : M.transition r.I 1 = some (1,.right,r.I)
  i0 : M.transition r.I 0 = some (0,.right,r.K)
  k0 : M.transition r.K 0 = some (1,.right,r.K)
  k1 : M.transition r.K 1 = some (1,.right,r.A)
  a1 : M.transition r.A 1 = some (1,.left,r.M)
  m1 : M.transition r.M 1 = some (0,.left,r.M)
  m0 : M.transition r.M 0 = some (0,.left,r.N)
  n1 : M.transition r.N 1 = some (1,.left,r.N)
  n0 : M.transition r.N 0 = some (1,.right,r.J)
  a0 : M.transition r.A 0 = some (0,.left,r.O)
  o1 : M.transition r.O 1 = some (1,.left,r.O)
  o0 : M.transition r.O 0 = some (1,.left,r.E)
  e1 : M.transition r.E 1 = some (1,.right,r.C)

structure Writer (r : Roles z) (M : Machine z 2) : Prop where
  c0 : M.transition r.C 0 = some (1,.left,r.R)
  e0 : M.transition r.E 0 = some (1,.right,r.Q)
  f0 : M.transition r.F 0 = some (0,.left,r.P)
  l0 : M.transition r.L 0 = some (1,.right,r.C)
  p0 : M.transition r.P 0 = some (0,.right,r.D)
  p1 : M.transition r.P 1 = some (1,.left,r.P)
  q0 : M.transition r.Q 0 = some (1,.right,r.R)
  q1 : M.transition r.Q 1 = some (1,.right,r.Q)
  r0 : M.transition r.R 0 = some (0,.left,r.P)
  r1 : M.transition r.R 1 = some (1,.left,r.S)
  s0 : M.transition r.S 0 = some (0,.left,r.O)
  s1 : M.transition r.S 1 = some (0,.left,r.L)
  d1 : M.transition r.D 1 = some (1,.left,r.F)
  d0 : M.transition r.D 0 = some (0,.right,r.L)
  o1 : M.transition r.O 1 = some (1,.left,r.O)
  o0 : M.transition r.O 0 = some (1,.left,r.E)
  l1 : M.transition r.L 1 = some (0,.right,r.C)

variable (r : Roles z)

def entry (L R : Half) (n : ℕ) : Cfg z 2 :=
  ⟨r.L,⟨1,L.cons 0,ones n (R.cons 0)⟩⟩

def tag (L : Half) (n : ℕ) := ones n ((L.cons 0).cons 0)

def accept (L R : Half) (n : ℕ) : Cfg z 2 :=
  ⟨r.L,Tape.mk' ((tag L n).cons 0) R⟩

/-- The restored composite is presented at Q, on the first blank
following the block. This interface does not specify E0 or Q1. -/
def reject (L R : Half) (n : ℕ) : Cfg z 2 :=
  ⟨r.Q,⟨0,ones (n+1) (L.cons 0),R⟩⟩

/-- D is at d+1. The old remainder marker k is the only hole. -/
def trial (L R : Half) (d k b : ℕ) : Cfg z 2 :=
  ⟨r.D,⟨1,ones (d-k) ((ones k (L.cons 0)).cons 0),ones b (R.cons 0)⟩⟩

/-- Head k+1. The negative trial bit c=0 stores zeros between d and
the moving frontier d+b+1. There are s more digits to process. -/
def loop (L R : Half) (k a b s : ℕ) : Cfg z 2 :=
  ⟨r.I,Tape.mk' ((ones k (L.cons 0)).cons 0)
    (ones a (zeros (b+1) (ones (s+1) (R.cons 0))))⟩

def forward (L R : Half) (k a b s : ℕ) : Cfg z 2 :=
  ⟨r.A,Tape.mk' (ones (b+1) ((ones a ((ones k (L.cons 0)).cons 0)).cons 0))
    (ones s (R.cons 0))⟩

def gate (L R : Half) (k a b : ℕ) : Cfg z 2 :=
  ⟨r.E,leftTape (ones a ((ones k (L.cons 0)).cons 0)) (ones (b+2) (R.cons 0))⟩

/-- At E0 the only missing digit is d-1. -/
def hit (L R : Half) (n d : ℕ) : Cfg z 2 :=
  ⟨r.E,⟨0,ones (d-1) (L.cons 0),ones (n+1-d) (R.cons 0)⟩⟩

variable {r} (h : Body r M)
include h

private theorem initial (L R : Half) (b : ℕ) :
    ReachPos M (entry r L R (b+2))
      ⟨r.D,Tape.mk' (ones 2 ((L.cons 0).cons 0)) (ones b (R.cons 0))⟩ := by
  refine reachPos_trans_reach (reachPos_one (stepR h.l1 _ _)) ?_
  rw [ones_succ (b+1),mk'_cons]
  refine reach_trans (reach_one (stepR h.c1 _ _)) ?_
  rw [ones_succ b,mk'_cons]
  exact reach_one (stepR h.b1 _ _)

private theorem reset (L R : Half) (d : ℕ) (hd : 1 ≤ d) :
    Reach M ⟨r.H,leftTape (ones d (L.cons 0)) R⟩
      ⟨r.I,Tape.mk' ((L.cons 0).cons 0) (ones (d-1) R)⟩ := by
  refine reach_trans (scanL11 h.h1 d _ _) ?_
  rw [mkL_cons]
  refine reach_trans (reach_one (stepR h.h0 _ _)) ?_
  obtain ⟨e,rfl⟩ : ∃ e, d=e+1 := ⟨d-1,by omega⟩
  rw [ones_succ e,mk'_cons]
  exact reach_one (stepR h.j1 _ _)

theorem launch (L R : Half) (d k b : ℕ) (hd : 2 ≤ d) (hk : k < d) :
    Reach M (trial r L R d k b) (loop r L R 0 (d-1) 0 b) := by
  unfold trial
  refine reach_trans (reach_one (stepL h.d1 _ _)) ?_
  rw [show d-k=d-k-1+1 by omega,ones_succ (d-k-1),mkL_cons]
  refine reach_trans (reach_one (stepL h.f1 _ _)) ?_
  refine reach_trans (scanL11 h.g1 (d-k-1) _ _) ?_
  rw [mkL_cons]
  refine reach_trans (reach_one (stepL h.g0 _ _)) ?_
  refine reach_trans (scanL11 h.h1 k _ _) ?_
  rw [mkL_cons,← ones_succ (d-k-1),← ones_add,show k+(d-k-1+1)=d by omega]
  refine reach_trans (reach_one (stepR h.h0 _ _)) ?_
  rw [show d=d-1+1 by omega,ones_succ (d-1),mk'_cons]
  exact reach_one (stepR h.j1 _ _)

theorem outbound (L R : Half) (k a b s : ℕ) :
    Reach M (loop r L R k a b s) (forward r L R k a b s) := by
  unfold loop
  refine reach_trans (scanR11 h.i1 a _ _) ?_
  rw [zeros_succ,mk'_cons]
  refine reach_trans (reach_one (stepR h.i0 _ _)) ?_
  refine reach_trans (scanR01 h.k0 b _ _) ?_
  rw [ones_succ s,mk'_cons]
  exact reach_one (stepR h.k1 _ _)

theorem returnN (L R : Half) (k a b s : ℕ) :
    Reach M (forward r L R k a b (s+1))
      ⟨r.J,Tape.mk' (ones (k+1) (L.cons 0)) (ones a (zeros (b+2) (ones (s+1) (R.cons 0))))⟩ := by
  unfold forward
  rw [ones_succ s,mk'_cons]
  refine reach_trans (reach_one (stepL h.a1 _ _)) ?_
  refine reach_trans (scanL10 h.m1 (b+1) _ _) ?_
  rw [mkL_cons]
  refine reach_trans (reach_one (stepL h.m0 _ _)) ?_
  refine reach_trans (scanL11 h.n1 a _ _) ?_
  rw [mkL_cons]
  exact reach_one (stepR h.n0 _ _)

theorem advance (L R : Half) (k a b s : ℕ) :
    Reach M (loop r L R k (a+1) b (s+1)) (loop r L R (k+1) a (b+1) s) := by
  refine reach_trans (outbound h _ _ _ _ _ _) ?_
  refine reach_trans (returnN h _ _ _ _ _ _) ?_
  rw [ones_succ a,mk'_cons]
  exact reach_one (stepR h.j1 _ _)

theorem wrap (L R : Half) (k b s : ℕ) :
    Reach M (loop r L R k 0 b (s+1)) (loop r L R 0 k (b+1) s) := by
  refine reach_trans (outbound h _ _ _ _ _ _) ?_
  refine reach_trans (returnN h _ _ _ _ _ _) ?_
  rw [ones_zero,zeros_succ (b+1),mk'_cons]
  refine reach_trans (reach_one (stepL h.j0 _ _)) ?_
  exact reset h L (zeros (b+2) (ones (s+1) (R.cons 0))) (k+1) (by omega)

theorem test (L R : Half) (k a b : ℕ) :
    Reach M (loop r L R k a b 0) (gate r L R k a b) := by
  refine reach_trans (outbound h _ _ _ _ _ _) ?_
  unfold forward
  rw [ones_zero,mk'_cons]
  refine reach_trans (reach_one (stepL h.a0 _ _)) ?_
  refine reach_trans (scanL11 h.o1 (b+1) _ _) ?_
  rw [mkL_cons]
  exact reach_one (stepL h.o0 _ _)


/-- After b advances the marker index is b mod d. The slice length s
is untouched until the next advance, which also covers the wrap case. -/
theorem count (L R : Half) (d b : ℕ) (hd : 2 ≤ d) : ∀ s,
    Reach M (loop r L R 0 (d-1) 0 (b+s))
      (loop r L R (b % d) (d-1-b % d) b s) := by
  induction b with
  | zero =>
    intro s
    rw [Nat.zero_add,Nat.zero_mod,Nat.sub_zero]
    exact reach_refl _
  | succ b ih =>
    intro s
    rw [show b+1+s=b+(s+1) by omega]
    refine reach_trans (ih (s+1)) ?_
    have hb := Nat.mod_lt b (show 0<d by omega)
    rw [Nat.add_mod b 1 d,Nat.mod_eq_of_lt (show 1 < d by omega)]
    by_cases last : b % d + 1 = d
    · rw [last,Nat.mod_self,Nat.sub_zero,show d-1-b % d=0 by omega]
      have a := wrap h L R (b % d) b s
      rw [show b % d=d-1 by omega] at a ⊢
      exact a
    · rw [Nat.mod_eq_of_lt (show b % d+1<d by omega),
        show d-1-b % d=(d-1-(b % d+1))+1 by omega]
      exact advance h _ _ _ _ _ _

theorem runTrial (L R : Half) (d k b : ℕ) (hd : 2 ≤ d) (hk : k < d) :
    Reach M (trial r L R d k b) (gate r L R (b % d) (d-1-b % d) b) :=
  reach_trans (launch h L R d k b hd hk)
    (reach_trans (count h L R d b hd 0) (test h _ _ _ _ _))

theorem retry (L R : Half) (k a b : ℕ) :
    Reach M (gate r L R k (a+1) b)
      ⟨r.D,Tape.mk' (ones (a+3) ((ones k (L.cons 0)).cons 0)) (ones b (R.cons 0))⟩ := by
  unfold gate
  rw [ones_succ a,mkL_cons]
  refine reach_trans (reach_one (stepR h.e1 _ _)) ?_
  rw [ones_succ (b+1),mk'_cons]
  refine reach_trans (reach_one (stepR h.c1 _ _)) ?_
  rw [ones_succ b,mk'_cons]
  exact reach_one (stepR h.b1 _ _)

omit h [NeZero z] in
private theorem divides (d b : ℕ) (hd : 2 ≤ d) :
    d ∣ d+b+1 ↔ b % d = d-1 := by
  rw [Nat.add_assoc,Nat.dvd_add_self_left,Nat.dvd_iff_mod_eq_zero,
    Nat.add_mod,Nat.mod_eq_of_lt (show 1<d by omega)]
  have lt := Nat.mod_lt b (show 0<d by omega)
  by_cases last : b % d + 1 = d
  · rw [last,Nat.mod_self]
    omega
  · rw [Nat.mod_eq_of_lt (show b % d+1<d by omega)]
    omega

def verdict (r : Roles z) (L R : Half) (n : ℕ) : Cfg z 2 :=
  if Nat.Prime n then accept r L R n else hit r L R n n.minFac

/-- d is the next possible divisor, k the surviving marker from the
previous trial. Induct on the number of digits still available. -/
theorem trials (L R : Half) (b d k : ℕ) (hd : 2 ≤ d) (hk : k<d)
    (ok : d ≤ (d+b+1).minFac) :
    Reach M (trial r L R d k b) (verdict r L R (d+b+1)) := by
  induction b using Nat.strongRecOn generalizing d k with
  | ind b ih =>
    refine reach_trans (runTrial h L R d k b hd hk) ?_
    have bound := Nat.mod_lt b (show 0<d by omega)
    by_cases yes : b % d = d-1
    · have dv := (divides d b hd).mpr yes
      have eq := le_antisymm ok (Nat.minFac_le_of_dvd hd dv)
      have comp : ¬ Nat.Prime (d+b+1) := by
        intro prime
        have e := prime.minFac_eq
        omega
      rw [yes,Nat.sub_self,verdict,ite_eq_right comp,← eq]
      unfold gate hit
      rw [ones_zero,mkL_cons,show d+b+1+1-d=b+2 by omega]
      exact reach_refl _
    · have ne : (d+b+1).minFac ≠ d := by
        intro eq
        have dv := Nat.minFac_dvd (d+b+1)
        rw [eq] at dv
        exact yes ((divides d b hd).mp dv)
      obtain ⟨a,eq⟩ : ∃ a, d-1-b % d=a+1 := ⟨d-1-b % d-1,by omega⟩
      rw [eq]
      refine reach_trans (retry h _ _ _ _ _) ?_
      cases b with
      | zero =>
        have le := Nat.minFac_le (show 0<d+0+1 by omega)
        have pr : Nat.Prime (d+0+1) := Nat.prime_def_minFac.mpr ⟨by omega,by omega⟩
        rw [Nat.zero_mod] at eq ⊢
        rw [verdict,ite_eq_left pr,ones_zero,ones_zero,mk'_cons]
        unfold accept tag
        rw [show a+3=d+0+1 by omega]
        exact reach_one (stepR h.d0 _ _)
      | succ b =>
        have go := ih b (by omega) (d+1) ((b+1) % d) (by omega) (by omega)
        rw [show d+1+b+1=d+(b+1)+1 by omega] at go
        have u := go (by omega)
        unfold trial at u
        rw [ones_succ b,mk'_cons,show a+3=d+1-(b+1) % d by omega]
        exact u

/-- Arithmetic is independent of K0/E0 repairs, the unit and the startup.
On a prime L is ready at the next block. On a composite E reads the
only hole, at the predecessor of the least prime factor. -/
theorem block (L R : Half) (n : ℕ) (hn : 2 ≤ n) :
    ReachPos M (entry r L R n) (verdict r L R n) := by
  obtain ⟨b,rfl⟩ : ∃ b, n=b+2 := ⟨n-2,by omega⟩
  refine reachPos_trans_reach (initial h L R b) ?_
  cases b with
  | zero =>
    rw [ones_zero,mk'_cons,verdict,ite_eq_left (by decide)]
    exact reach_one (stepR h.d0 _ _)
  | succ b =>
    have u := trials h L R b 2 0 (by decide) (by decide)
      (Nat.minFac_prime (by omega)).two_le
    rw [show 2+b+1=b+1+2 by omega] at u
    rw [ones_succ b,mk'_cons]
    exact u

theorem prime (L R : Half) (n : ℕ) (hn : Nat.Prime n) :
    ReachPos M (entry r L R n) (accept r L R n) := by
  have e := block h L R n hn.two_le
  rw [verdict,ite_eq_left hn] at e
  exact e

theorem composite (L R : Half) (n : ℕ) (hn : 2 ≤ n) (comp : ¬ Nat.Prime n) :
    ReachPos M (entry r L R n) (hit r L R n n.minFac) := by
  have e := block h L R n hn
  rw [verdict,ite_eq_right comp] at e
  exact e

omit h


def input (r : Roles z) (p q : ℕ) := entry r B0 (ones (q+1) B0) p

/-- This version of the arithmetic specification can be supplied by
another divider. The block immediately beyond either delimiter is arbitrary. -/
def Ports (r : Roles z) (M : Machine z 2) : Prop :=
  ∀ (L R : Half) (n : ℕ), 2 ≤ n →
    (Nat.Prime n → ReachPos M (entry r L R n) (accept r L R n)) ∧
    (¬ Nat.Prime n → ReachPos M (entry r L R n) (reject r L R n))

variable (u : Writer r M)
include u

theorem repair (L R : Half) (n d : ℕ) (hd : 1 ≤ d) (hi : d ≤ n) :
    Reach M (hit r L R n d) (reject r L R n) := by
  refine reach_trans (reach_one (stepR u.e0 _ _)) ?_
  rw [← ones_succ (d-1),show d-1+1=d by omega]
  refine reach_trans (scanR11 u.q1 (n+1-d) _ _) ?_
  rw [mk'_cons,← ones_add,show n+1-d+d=n+1 by omega]
  exact reach_refl _

include h in
theorem ports : Ports r M := by
  intro L R n hn
  exact ⟨prime h L R n,fun comp =>
    reachPos_trans_reach (composite h L R n hn comp)
      (repair u _ _ _ _ (Nat.minFac_pos n) (Nat.minFac_le (by omega)))⟩

/-- Pass a single zero on a leftward P sweep. -/
theorem skip (L R : Half) :
    Reach M ⟨r.P,⟨0,L,R.cons 1⟩⟩
      ⟨r.P,leftTape L ((R.cons 1).cons 0)⟩ := by
  refine reach_trans (reach_one (stepR u.p0 _ _)) ?_
  rw [mk'_cons]
  refine reach_trans (reach_one (stepL u.d1 _ _)) ?_
  rw [mkL_cons]
  exact reach_one (stepL u.f0 _ _)

/-- The second consecutive zero turns back to the first one. -/
theorem home (p : ℕ) (R : Half) (hp : 1 ≤ p) :
    Reach M ⟨r.P,leftTape (ones p B0) R⟩ ⟨r.L,Tape.mk' B0 (ones p R)⟩ := by
  refine reach_trans (scanL11 u.p1 p _ _) ?_
  obtain ⟨a,rfl⟩ : ∃ a, p=a+1 := ⟨p-1,by omega⟩
  rw [ones_succ a]
  refine reach_trans (skip u B0 _) ?_
  refine reach_trans (reach_one (stepR u.p0 B0 _)) ?_
  rw [mk'_cons,B0_cons_zero]
  exact reach_one (stepR u.d0 _ _)

theorem leftReturn (p q : ℕ) (hp : 1 ≤ p) :
    Reach M (reject r B0 (ones (q+1) B0) p) (input r (p-1) (q+1)) := by
  unfold reject
  rw [B0_cons_zero,ones_succ p,ones_succ q]
  refine reach_trans (reach_one (stepR u.q0 _ _)) ?_
  rw [mk'_cons]
  refine reach_trans (reach_one (stepL u.r1 _ _)) ?_
  rw [mkL_cons]
  refine reach_trans (reach_one (stepL u.s1 _ _)) ?_
  rw [mkL_cons]
  refine reach_trans (reach_one (stepR u.l1 _ _)) ?_
  rw [mk'_cons]
  refine reach_trans (reach_one (stepL u.c0 _ _)) ?_
  rw [mkL_cons]
  refine reach_trans (reach_one (stepL u.r0 _ _)) ?_
  refine reach_trans (home u p _ hp) ?_
  rw [show p=p-1+1 by omega,ones_succ (p-1),mk'_cons]
  exact reach_refl _

theorem rightReturn (p q : ℕ) (hp : 1 ≤ p) :
    Reach M (reject r (tag B0 p) B0 q) (input r (p-1) (q+1)) := by
  refine reach_trans (reach_one (stepR u.q0 _ _)) ?_
  refine reach_trans (reach_one (stepL u.r0 _ _)) ?_
  rw [← ones_succ (q+1),show B0.tail = B0 by rfl,B0_cons_zero]
  refine reach_trans (scanL11 u.p1 (q+2) _ _) ?_
  rw [mkL_cons,ones_succ (q+1)]
  refine reach_trans (skip u _ _) ?_
  unfold tag
  rw [B0_cons_zero]
  refine reach_trans (home u p _ hp) ?_
  rw [show p=p-1+1 by omega,ones_succ (p-1),mk'_cons]
  exact reach_refl _

theorem append (p q : ℕ) :
    Reach M (accept r (tag B0 p) B0 q) (reject r B0 (ones 2 B0) (p+q+1)) := by
  change Reach M ⟨r.L,⟨0,(tag (tag B0 p) q).cons 0,B0⟩⟩ _
  refine reach_trans (reach_one (stepR u.l0 _ _)) ?_
  refine reach_trans (reach_one (stepL u.c0 ((tag (tag B0 p) q).cons 0 |>.cons 1) B0)) ?_
  rw [mkL_cons]
  refine reach_trans (reach_one (stepL u.r1 _ _)) ?_
  rw [mkL_cons]
  refine reach_trans (reach_one (stepL u.s0 _ _)) ?_
  unfold tag
  refine reach_trans (scanL11 u.o1 q _ _) ?_
  rw [mkL_cons]
  refine reach_trans (reach_one (stepL u.o0 _ _)) ?_
  rw [mkL_cons]
  refine reach_trans (reach_one (stepR u.e0 _ _)) ?_
  rw [← ones_succ q,← ones_succ p]
  refine reach_trans (scanR11 u.q1 (q+1) _ _) ?_
  rw [mk'_cons,← ones_add,show q+1+(p+1)=p+q+1+1 by omega,B0_cons_zero]
  exact reach_refl _

/-- Positive reachability for either branch, independent of the
particular implementation of the arithmetic. -/
theorem pairsFromPorts (spec : Ports r M) (p q : ℕ) (hp : 2 ≤ p) (hq : 2 ≤ q) :
    (Nat.Prime p ∧ Nat.Prime q → ReachPos M (input r p q) (input r (p+q) 2)) ∧
    (¬ (Nat.Prime p ∧ Nat.Prime q) → ReachPos M (input r p q) (input r (p-1) (q+1))) := by
  have s := spec B0 (ones (q+1) B0) p hp
  have enter (pr : Nat.Prime p) :
      ReachPos M (input r p q) (entry r (tag B0 p) B0 q) := by
    have a := s.1 pr
    unfold accept at a
    rw [ones_succ q,mk'_cons] at a
    unfold entry
    rw [B0_cons_zero]
    exact a
  have t := spec (tag B0 p) B0 q hq
  constructor
  · rintro ⟨pp,pq⟩
    refine reachPos_trans_reach (reachPos_trans (enter pp) (t.1 pq)) ?_
    exact reach_trans (append u p q) (leftReturn u (p+q+1) 1 (by omega))
  · intro bad
    by_cases pp : Nat.Prime p
    · have nq := fun pq => bad ⟨pp,pq⟩
      exact reachPos_trans_reach (reachPos_trans (enter pp) (t.2 nq))
        (rightReturn u p q (by omega))
    · exact reachPos_trans_reach (s.2 pp) (leftReturn u p q (by omega))
omit u


/-- The issued Boolean tape semantics, generalized to any state count. -/
def pair (e : Fin z) (p q : ℕ) : FlatCfg z :=
  (e,fun i : ℤ => decide ((0 ≤ i ∧ i ≤ (p : ℤ)) ∨
    ((p : ℤ)+2 ≤ i ∧ i ≤ (p : ℤ)+q+2)))
def output (s : Fin z) (n : ℕ) : FlatCfg z :=
  (s,fun i : ℤ => decide (i = -1 ∨ (1 ≤ i ∧ i ≤ (n : ℤ))))
def blank (e : Fin z) : FlatCfg z := (e,fun _ => false)
def run (T : FlatMachine z) (c : FlatCfg z) (n : ℕ) := iter (flatStep T) c n
def reaches (T : FlatMachine z) (c d : FlatCfg z) :=
  ∃ t : ℕ, 0 < t ∧ run T c t = some d
def pairRules (T : FlatMachine z) (e : Fin z) : Prop :=
  ∀ p q : ℕ, 2 ≤ p → 2 ≤ q →
    (Nat.Prime p ∧ Nat.Prime q → reaches T (pair e p q) (pair e (p+q) 2)) ∧
    (¬ (Nat.Prime p ∧ Nat.Prime q) → reaches T (pair e p q) (pair e (p-1) (q+1)))

omit [NeZero z] in
theorem inputView (r : Roles z) (p q : ℕ) : toFlat (input r p q) = pair r.L p q := by
  refine Prod.ext rfl (funext fun i => ?_)
  cases i with
  | negSucc n =>
    change readBit (B0.nth n) = decide _
    rw [nth_blank,bit_zero]
    exact (decide_eq_false (by omega)).symm
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ n =>
      change readBit ((ones p ((ones (q+1) B0).cons 0)).nth n) = decide _
      rw [pair_right]
      apply decide_eq_decide.mpr
      rw [show Int.ofNat (n+1) = (n : ℤ)+1 by
        change ((n+1 : ℕ) : ℤ) = _
        omega]
      omega

theorem flatReach {T : FlatMachine z} {c d : Cfg z 2}
    (a : ReachPos (liftMachine T) c d) :
    reaches T (toFlat c) (toFlat d) := by
  obtain ⟨n,hn,e⟩ := a
  have t := run_toFlat T c n
  rw [e,Option.map_some] at t
  exact ⟨n,hn,t.symm⟩

theorem allPairs {T : FlatMachine z} (writer : Writer r (liftMachine T))
    (spec : Ports r (liftMachine T)) : pairRules T r.L := by
  intro p q hp hq
  have t := pairsFromPorts writer spec p q hp hq
  constructor
  · intro ok
    have x := flatReach (T:=T) (t.1 ok)
    rw [inputView,inputView] at x
    exact x
  · intro no
    have x := flatReach (T:=T) (t.2 no)
    rw [inputView,inputView] at x
    exact x

theorem unit {T : FlatMachine z} (a : Body r (liftMachine T)) (q : ℕ) :
    run T (pair r.L 1 q) 2 = some (output r.B (q+1)) := by
  have x := step_one (stepR a.l1 B0 (((ones (q+1) B0).cons 0).cons 1))
  rw [mk'_cons] at x
  have y := nSteps_bind_eq x (step_one (stepR a.c1 _ _))
  rw [mk'_cons,B0_cons_zero] at y
  have t := run_toFlat T (input r 1 q) 2
  have v : nSteps (liftMachine T) 2 (input r 1 q) =
      some ⟨r.B,⟨0,B0.cons 1,ones (q+1) B0⟩⟩ := y
  rw [inputView,v,Option.map_some] at t
  refine t.symm.trans (congrArg some (Prod.ext rfl (funext fun i => ?_)))
  cases i with
  | negSucc n =>
    cases n with
    | zero => rfl
    | succ n =>
      change readBit (B0.nth n) = decide _
      rw [nth_blank,bit_zero]
      exact (decide_eq_false (by omega)).symm
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ n =>
      change readBit ((ones (q+1) B0).nth n) = decide _
      rw [nth_ones,nth_blank,show Int.ofNat (n+1) = (n : ℤ)+1 by
        change ((n+1 : ℕ) : ℤ) = _
        omega]
      split
      · rw [bit_one]; exact (decide_eq_true (by omega)).symm
      · rw [bit_zero]; exact (decide_eq_false (by omega)).symm

def table : FlatMachine 19 := ![
  (some (false,false,14),some (true,false,12)),
  (none,some (true,true,3)),
  (some (true,false,17),some (true,true,1)),
  (some (false,true,11),some (true,false,5)),
  (some (true,true,16),some (true,true,2)),
  (some (false,false,15),some (false,false,6)),
  (some (true,false,7),some (true,false,6)),
  (some (false,true,9),some (true,false,7)),
  (some (false,true,10),some (true,true,8)),
  (some (false,false,7),some (false,true,8)),
  (some (true,true,10),some (true,true,0)),
  (some (true,true,2),some (false,true,2)),
  (some (false,false,13),some (false,false,12)),
  (some (true,true,9),some (true,false,13)),
  (some (true,false,4),some (true,false,14)),
  (some (false,true,3),some (true,false,15)),
  (some (true,true,17),some (true,true,16)),
  (some (false,false,15),some (true,false,18)),
  (some (false,false,14),some (false,false,11))]

def labels : Roles 19 := ⟨0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18⟩

theorem coreOK : Body labels (liftMachine table) := by constructor <;> rfl
theorem writerOK : Writer labels (liftMachine table) := by constructor <;> rfl

theorem pairs : pairRules table 11 :=
  allPairs (T:=table) writerOK (ports coreOK writerOK)

theorem twoSteps (q : ℕ) : run table (pair 11 1 q) 2 = some (output 1 (q+1)) :=
  unit (T:=table) coreOK q

theorem halt (n : ℕ) : flatStep table (output 1 n) = none := rfl

def start : Cfg 19 2 := ⟨14,⟨0,B0,B0⟩⟩

theorem startView : toFlat start = blank 14 := by
  refine Prod.ext rfl (funext fun i => ?_)
  cases i with
  | negSucc n =>
    change readBit (B0.nth n) = false
    rw [nth_blank,bit_zero]
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ n =>
      change readBit (B0.nth n) = false
      rw [nth_blank,bit_zero]

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1400000 in
theorem boot42 : run table (blank 14) 42 = some (pair 11 2 2) := by
  have x : nSteps (liftMachine table) 42 start = some (input labels 2 2) := by rfl
  have y := run_toFlat table start 42
  rw [x,Option.map_some,inputView,startView] at y
  exact y.symm


/-- In the very same numbering A0 goes to O on a blank tape. -/
theorem boot43 : run table (blank 0) 43 = some (pair 11 2 2) := by
  have first : flatStep table (blank 0) = some (blank 14) := by
    change some ((14 : Fin 19),fun i : ℤ => if i+(-1)=0 then false else false) = _
    simp only [ite_self]
    rfl
  have tail (n : ℕ) : run table (blank 0) (1+n) = run table (blank 14) n := by
    induction n with
    | zero => exact first
    | succ n ih =>
      change (run table (blank 0) (1+n)).bind (flatStep table) =
        (run table (blank 14) n).bind (flatStep table)
      rw [ih]
  exact (tail 42).trans boot42

/-- Flat pair interface for state assignments into any state count,
including noninjective assignments. -/
def assign (f : Fin 19 → Fin z) : Roles z := ⟨f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7, f 8, f 9, f 10, f 11, f 12, f 13, f 14, f 15, f 16, f 17, f 18⟩

def moves (T : FlatMachine z) (f : Fin 19 → Fin z) : Prop :=
  (T (f 11)).2 = some (false,true,f 2) ∧
  (T (f 2)).2 = some (true,true,f 1) ∧
  (T (f 1)).2 = some (true,true,f 3) ∧
  (T (f 3)).1 = some (false,true,f 11) ∧
  (T (f 3)).2 = some (true,false,f 5) ∧
  (T (f 5)).2 = some (false,false,f 6) ∧
  (T (f 6)).2 = some (true,false,f 6) ∧
  (T (f 6)).1 = some (true,false,f 7) ∧
  (T (f 7)).2 = some (true,false,f 7) ∧
  (T (f 7)).1 = some (false,true,f 9) ∧
  (T (f 9)).2 = some (false,true,f 8) ∧
  (T (f 9)).1 = some (false,false,f 7) ∧
  (T (f 8)).2 = some (true,true,f 8) ∧
  (T (f 8)).1 = some (false,true,f 10) ∧
  (T (f 10)).1 = some (true,true,f 10) ∧
  (T (f 10)).2 = some (true,true,f 0) ∧
  (T (f 0)).2 = some (true,false,f 12) ∧
  (T (f 12)).2 = some (false,false,f 12) ∧
  (T (f 12)).1 = some (false,false,f 13) ∧
  (T (f 13)).2 = some (true,false,f 13) ∧
  (T (f 13)).1 = some (true,true,f 9) ∧
  (T (f 0)).1 = some (false,false,f 14) ∧
  (T (f 14)).2 = some (true,false,f 14) ∧
  (T (f 14)).1 = some (true,false,f 4) ∧
  (T (f 4)).2 = some (true,true,f 2)

omit [NeZero z] in
theorem bodyOfMoves {T : FlatMachine z} {f : Fin 19 → Fin z} (h : moves T f) :
    Body (assign f) (liftMachine T) := by
  obtain ⟨m23,m5,m3,m6,m7,m11,m13,m12,m15,m14,m19,m18,m17,m16,m20,m21,m1,m25,m24,m27,m26,m0,m29,m28,m9⟩ := h
  constructor
  · change ((T (f 11)).2).map liftMove = _
    rw [m23]
    rfl
  · change ((T (f 2)).2).map liftMove = _
    rw [m5]
    rfl
  · change ((T (f 1)).2).map liftMove = _
    rw [m3]
    rfl
  · change ((T (f 3)).1).map liftMove = _
    rw [m6]
    rfl
  · change ((T (f 3)).2).map liftMove = _
    rw [m7]
    rfl
  · change ((T (f 5)).2).map liftMove = _
    rw [m11]
    rfl
  · change ((T (f 6)).2).map liftMove = _
    rw [m13]
    rfl
  · change ((T (f 6)).1).map liftMove = _
    rw [m12]
    rfl
  · change ((T (f 7)).2).map liftMove = _
    rw [m15]
    rfl
  · change ((T (f 7)).1).map liftMove = _
    rw [m14]
    rfl
  · change ((T (f 9)).2).map liftMove = _
    rw [m19]
    rfl
  · change ((T (f 9)).1).map liftMove = _
    rw [m18]
    rfl
  · change ((T (f 8)).2).map liftMove = _
    rw [m17]
    rfl
  · change ((T (f 8)).1).map liftMove = _
    rw [m16]
    rfl
  · change ((T (f 10)).1).map liftMove = _
    rw [m20]
    rfl
  · change ((T (f 10)).2).map liftMove = _
    rw [m21]
    rfl
  · change ((T (f 0)).2).map liftMove = _
    rw [m1]
    rfl
  · change ((T (f 12)).2).map liftMove = _
    rw [m25]
    rfl
  · change ((T (f 12)).1).map liftMove = _
    rw [m24]
    rfl
  · change ((T (f 13)).2).map liftMove = _
    rw [m27]
    rfl
  · change ((T (f 13)).1).map liftMove = _
    rw [m26]
    rfl
  · change ((T (f 0)).1).map liftMove = _
    rw [m0]
    rfl
  · change ((T (f 14)).2).map liftMove = _
    rw [m29]
    rfl
  · change ((T (f 14)).1).map liftMove = _
    rw [m28]
    rfl
  · change ((T (f 4)).2).map liftMove = _
    rw [m9]
    rfl

def nextBlock (e : Fin z) (p q : ℕ) : FlatCfg z :=
  (e,fun i : ℤ =>
    let j := i + (p : ℤ) + 2
    decide ((1 ≤ j ∧ j ≤ (p : ℤ)) ∨ ((p : ℤ)+2 ≤ j ∧ j ≤ (p : ℤ)+q+2)))

def factorHole (e : Fin z) (p q : ℕ) : FlatCfg z :=
  (e,fun i : ℤ =>
    let j := i + (p.minFac : ℤ) - 1
    decide ((0 ≤ j ∧ j ≤ (p : ℤ) ∧ j+1 ≠ (p.minFac : ℤ)) ∨
      ((p : ℤ)+2 ≤ j ∧ j ≤ (p : ℤ)+q+2)))

private theorem atCons (L : Half) (b : Fin 2) (n : ℕ) :
    (L.cons b).nth n = if n = 0 then b else L.nth (n-1) := by
  cases n <;> simp

omit [NeZero z] in
theorem acceptView (r : Roles z) (p q : ℕ) :
    toFlat (accept r B0 (ones (q+1) B0) p) = nextBlock r.L p q := by
  unfold accept
  rw [ones_succ q,mk'_cons]
  refine Prod.ext rfl (funext fun i => ?_)
  cases i with
  | negSucc n =>
    change readBit (((tag B0 p).cons 0).nth n) = decide _
    simp only [tag,B0_cons_zero,atCons,nth_ones,nth_blank]
    split_ifs <;> simp only [bit_zero,bit_one] <;>
      first | exact (decide_eq_true (by omega)).symm | exact (decide_eq_false (by omega)).symm
  | ofNat n =>
    cases n with
    | zero =>
      change readBit 1 = decide _
      rw [bit_one,show Int.ofNat 0=(0:ℤ) by rfl]
      exact (decide_eq_true (by omega)).symm
    | succ n =>
      change readBit ((ones q B0).nth n) = decide _
      rw [nth_ones,nth_blank,show Int.ofNat (n+1)=(n:ℤ)+1 by
        change ((n+1 : ℕ) : ℤ) = _
        omega]
      split
      · rw [bit_one]; exact (decide_eq_true (by omega)).symm
      · rw [bit_zero]; exact (decide_eq_false (by omega)).symm

omit [NeZero z] in
theorem hitView (r : Roles z) (p q : ℕ) (hp : 2 ≤ p) :
    toFlat (hit r B0 (ones (q+1) B0) p p.minFac) = factorHole r.E p q := by
  have low := (Nat.minFac_prime (show p≠1 by omega)).two_le
  have high := Nat.minFac_le (show 0<p by omega)
  refine Prod.ext rfl (funext fun i => ?_)
  cases i with
  | negSucc n =>
    change readBit ((ones (p.minFac-1) (B0.cons 0)).nth n) = decide _
    rw [B0_cons_zero,nth_ones,nth_blank]
    split
    · rw [bit_one]; exact (decide_eq_true (by omega)).symm
    · rw [bit_zero]; exact (decide_eq_false (by omega)).symm
  | ofNat n =>
    cases n with
    | zero =>
      change readBit 0 = decide _
      rw [bit_zero,show Int.ofNat 0=(0:ℤ) by rfl]
      exact (decide_eq_false (by omega)).symm
    | succ n =>
      change readBit ((ones (p+1-p.minFac) ((ones (q+1) B0).cons 0)).nth n) = decide _
      rw [pair_right,show Int.ofNat (n+1)=(n:ℤ)+1 by
        change ((n+1 : ℕ) : ℤ) = _
        omega]
      apply decide_eq_decide.mpr
      omega

def Portable : Prop :=
  ∀ (k : ℕ) (T : FlatMachine k) (f : Fin 19 → Fin k), moves T f →
    ∀ p q : ℕ, 2 ≤ p →
      (Nat.Prime p → reaches T (pair (f 11) p q) (nextBlock (f 11) p q)) ∧
      (¬ Nat.Prime p → reaches T (pair (f 11) p q) (factorHole (f 4) p q))

theorem portable : Portable := by
  intro k T f eq p q hp
  let _ : NeZero k := ⟨by have := (f 0).isLt;omega⟩
  have b := bodyOfMoves eq
  constructor
  · intro pr
    have e := flatReach (T:=T) (prime b B0 (ones (q+1) B0) p pr)
    change reaches T (toFlat (input (assign f) p q)) _ at e
    rw [inputView,acceptView] at e
    exact e
  · intro bad
    have e := flatReach (T:=T) (composite b B0 (ones (q+1) B0) p hp bad)
    change reaches T (toFlat (input (assign f) p q)) _ at e
    rw [inputView,hitView _ _ _ hp] at e
    exact e

theorem result :
    Portable ∧
    run table (blank 14) 42 = some (pair 11 2 2) ∧
    run table (blank 0) 43 = some (pair 11 2 2) ∧
    pairRules table 11 ∧
    (∀ q, run table (pair 11 1 q) 2 = some (output 1 (q+1))) ∧
    (∀ n, flatStep table (output 1 n) = none) :=
  ⟨portable,boot42,boot43,pairs,twoSteps,halt⟩

#print axioms result

end LC18TriProof

