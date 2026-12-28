import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Nat.BinaryRec
import Mathlib.Logic.Equiv.Basic

/-
Copyright (c) 2026 Google LLC. All rights reserved.
Apache-2.0. Modified in Goldbach Machine Lab for the 18-state contract,
including the packed half-tape bridge and pair semantics.
-/

/- The Boolean semantics below specialize the issued TmGoldbach18BehaviorChallenge
statement. The binary half-tape certificate uses Mathlib's Nat.bit and Nat.testBit.
For the reference machine and symbolic-execution background see Teruhashisama,
with Gemini-neon assistance, Google DeepMind Cryptids, revision
e525a72eafd243c034206e4a1ac2220f63661518, Apache License 2.0. -/

namespace TMBridge

abbrev State := Fin 18
abbrev Cfg := State × (ℤ → Bool)
abbrev Move := Bool × Bool × State
abbrev Machine := State → Option Move × Option Move

def step (M : Machine) (c : Cfg) : Option Cfg :=
  let row := M c.1
  (if c.2 0 then row.2 else row.1).map fun (bit, right, q) =>
    let displacement : ℤ := if right then 1 else -1
    (q, fun i =>
      let j := i + displacement
      if j = 0 then bit else c.2 j)

def run (M : Machine) (c : Cfg) (t : ℕ) : Option Cfg :=
  Nat.rec (motive := fun _ => Option Cfg) (some c)
    (fun _ previous => previous.bind (step M)) t

def blank (start : State) : Cfg := (start, fun _ => false)

def pair (entry : State) (p q : ℕ) : Cfg :=
  (entry, fun i : ℤ => decide ((0 ≤ i ∧ i ≤ (p : ℤ)) ∨
    ((p : ℤ) + 2 ≤ i ∧ i ≤ (p : ℤ) + (q : ℤ) + 2)))

def output (stop : State) (n : ℕ) : Cfg :=
  (stop, fun i : ℤ => decide (i = -1 ∨ (1 ≤ i ∧ i ≤ (n : ℤ))))

def ReachPos (M : Machine) (c d : Cfg) : Prop :=
  ∃ t : ℕ, 0 < t ∧ run M c t = some d

def PairRules (M : Machine) (entry : State) : Prop :=
  ∀ p q : ℕ, 2 ≤ p → 2 ≤ q →
    (Nat.Prime p ∧ Nat.Prime q → ReachPos M (pair entry p q) (pair entry (p + q) 2)) ∧
    (¬ (Nat.Prime p ∧ Nat.Prime q) → ReachPos M (pair entry p q) (pair entry (p - 1) (q + 1)))

/- The low bits of L and R are the cell at -1 and the cell under the head.
All higher unwritten cells are automatically zero, in either direction. -/
abbrev Packed := State × ℕ × ℕ

def tape (L R : ℕ) : ℤ → Bool
  | .ofNat n => R.testBit n
  | .negSucc n => L.testBit n

def unpack (c : Packed) : Cfg := (c.1, tape c.2.1 c.2.2)

def packedStep (M : Machine) (c : Packed) : Option Packed :=
  let L := c.2.1
  let R := c.2.2
  let row := M c.1
  (if R.testBit 0 then row.2 else row.1).map fun (b, right, q) =>
    if right then (q, Nat.bit b L, R / 2)
    else (q, L / 2, Nat.bit (L.testBit 0) (Nat.bit b (R / 2)))

def packedRun (M : Machine) (c : Packed) (t : ℕ) : Option Packed :=
  Nat.rec (motive := fun _ => Option Packed) (some c)
    (fun _ previous => previous.bind (packedStep M)) t

private theorem rightTape (L R : ℕ) (b : Bool) (i : ℤ) :
    tape (Nat.bit b L) (R / 2) i =
      if i + 1 = 0 then b else tape L R (i + 1) := by
  cases i with
  | ofNat n =>
    rw [ite_eq_right (by change (n : ℤ) + 1 ≠ 0; omega),
      show Int.ofNat n + 1 = Int.ofNat (n + 1) by rfl]
    exact Nat.testBit_div_two R n
  | negSucc n =>
    cases n with
    | zero => exact Nat.testBit_bit_zero b L
    | succ k =>
      rw [ite_eq_right (by omega), show Int.negSucc (k + 1) + 1 = Int.negSucc k by omega]
      simp only [tape, Nat.testBit_succ, Nat.bit_div_two]

private theorem leftTape (L R : ℕ) (b : Bool) (i : ℤ) :
    tape (L / 2) (Nat.bit (L.testBit 0) (Nat.bit b (R / 2))) i =
      if i + (-1) = 0 then b else tape L R (i + (-1)) := by
  cases i with
  | negSucc n =>
    rw [ite_eq_right (by omega), show Int.negSucc n + (-1) = Int.negSucc (n + 1) by omega]
    exact Nat.testBit_div_two L n
  | ofNat n =>
    cases n with
    | zero => exact Nat.testBit_bit_zero (L.testBit 0) _
    | succ k =>
      rw [show Int.ofNat (k + 1) + (-1) = Int.ofNat k by
        change ((k + 1 : ℕ) : ℤ) + (-1) = (k : ℤ)
        omega]
      cases k with
      | zero =>
        rw [ite_eq_left (by rfl)]
        simp only [tape, Nat.testBit_succ, Nat.bit_div_two, Nat.testBit_bit_zero]
      | succ j =>
        rw [ite_eq_right (by change ((j + 1 : ℕ) : ℤ) ≠ 0; omega)]
        simp only [tape, Nat.testBit_succ, Nat.bit_div_two]

theorem packedStep_ok (M : Machine) (c : Packed) :
    (packedStep M c).map unpack = step M (unpack c) := by
  rcases c with ⟨s,L,R⟩
  unfold packedStep step
  dsimp only [unpack]
  change (Option.map _ (if R.testBit 0 then (M s).2 else (M s).1)).map unpack =
    Option.map _ (if R.testBit 0 then (M s).2 else (M s).1)
  cases (if R.testBit 0 then (M s).2 else (M s).1) with
  | none => rfl
  | some mv =>
    rcases mv with ⟨b,dir,q⟩
    apply congrArg some
    apply Prod.ext
    · cases dir <;> rfl
    · funext i
      cases dir
      · exact leftTape L R b i
      · exact rightTape L R b i

theorem packedRun_ok (M : Machine) (c : Packed) (t : ℕ) :
    (packedRun M c t).map unpack = run M (unpack c) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change ((packedRun M c t).bind (packedStep M)).map unpack =
      (run M (unpack c) t).bind (step M)
    rw [← ih]
    cases packedRun M c t with
    | none => rfl
    | some d => exact packedStep_ok M d

theorem unpack_blank (s : State) : unpack (s, 0, 0) = blank s := by
  refine Prod.ext rfl (funext fun i => ?_)
  cases i <;> exact Nat.zero_testBit _

theorem unpack_pair22 (entry : State) : unpack (entry, 0, 119) = pair entry 2 2 := by
  refine Prod.ext rfl (funext fun i => ?_)
  change tape 0 119 i = decide _
  cases i with
  | negSucc n =>
    rw [tape, Nat.zero_testBit]
    exact (decide_eq_false (by omega)).symm
  | ofNat n =>
    by_cases h : n < 7
    · have e : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 := by omega
      rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    · rw [tape, Nat.testBit_lt_two_pow (by
        have hpow : 2 ^ 7 ≤ (2 : ℕ) ^ n := Nat.pow_le_pow_right (by decide) (by omega)
        exact lt_of_lt_of_le (by decide) hpow)]
      rw [show Int.ofNat n = (n : ℤ) by rfl]
      exact (decide_eq_false (by omega)).symm

theorem bootAt (M : Machine) (start entry : State) (t : ℕ) (ht : 0 < t)
    (h : packedRun M (start, 0, 0) t = some (entry, 0, 119)) :
    ReachPos M (blank start) (pair entry 2 2) := by
  have e := packedRun_ok M (start, 0, 0) t
  rw [h, Option.map_some, unpack_blank, unpack_pair22] at e
  exact ⟨t, ht, e.symm⟩

theorem boot (M : Machine) (entry : State) (t : ℕ) (ht : 0 < t)
    (h : packedRun M (0, 0, 0) t = some (entry, 0, 119)) :
    ReachPos M (blank 0) (pair entry 2 2) :=
  bootAt M 0 entry t ht h

theorem exitTwo (M : Machine) (entry via stop : State)
    (h₁ : (M entry).2 = some (false, true, via))
    (h₂ : (M via).2 = some (true, true, stop)) :
    ∀ q : ℕ, 2 ≤ q → ReachPos M (pair entry 1 q) (output stop (q + 1)) := by
  intro q _
  let a := (pair entry 1 q).2
  let d : Cfg := (via, fun i => if i + 1 = 0 then false else a (i + 1))
  have s₁ : step M (pair entry 1 q) = some d := by
    change (M entry).2.map _ = _
    rw [h₁]
    rfl
  have s₂ : step M d = some (output stop (q + 1)) := by
    change (M via).2.map _ = _
    rw [h₂]
    apply congrArg some
    refine Prod.ext rfl (funext fun i => ?_)
    change (if i + 1 = 0 then true else if i + 1 + 1 = 0 then false else a (i + 1 + 1)) =
      decide (i = -1 ∨ (1 ≤ i ∧ i ≤ ((q + 1 : ℕ) : ℤ)))
    dsimp only [a, pair]
    split_ifs
    · exact (decide_eq_true (by omega)).symm
    · exact (decide_eq_false (by omega)).symm
    · exact decide_eq_decide.mpr (by omega)
  refine ⟨2, by decide, ?_⟩
  change (step M (pair entry 1 q)).bind (step M) = _
  rw [s₁]
  exact s₂

theorem stopBlank (M : Machine) (stop : State) (h : (M stop).1 = none) :
    ∀ n : ℕ, step M (output stop n) = none := by
  intro n
  change (M stop).1.map _ = none
  rw [h]
  rfl

theorem finish (M : Machine) (entry stop : State) (hne : entry ≠ stop)
    (hboot : ReachPos M (blank 0) (pair entry 2 2))
    (hpairs : PairRules M entry)
    (hexit : ∀ q : ℕ, 2 ≤ q → ReachPos M (pair entry 1 q) (output stop (q + 1)))
    (hhalt : ∀ n : ℕ, step M (output stop n) = none) :
    ∃ (T : Machine) (e s : State), e ≠ s ∧
      ReachPos T (blank 0) (pair e 2 2) ∧ PairRules T e ∧
      (∀ q : ℕ, 2 ≤ q → ReachPos T (pair e 1 q) (output s (q + 1))) ∧
      ∀ n : ℕ, step T (output s n) = none :=
  ⟨M, entry, stop, hne, hboot, hpairs, hexit, hhalt⟩

/- Rename states only after proving the dynamics with their original labels. -/
def relabel (π : Equiv.Perm State) (M : Machine) : Machine := fun q =>
  let row := M (π.symm q)
  let f := fun m : Move => (m.1, m.2.1, π m.2.2)
  (row.1.map f, row.2.map f)

def relabelCfg (π : Equiv.Perm State) (c : Cfg) : Cfg := (π c.1, c.2)

theorem relabel_step (π : Equiv.Perm State) (M : Machine) (c : Cfg) :
    step (relabel π M) (relabelCfg π c) = (step M c).map (relabelCfg π) := by
  rcases c with ⟨q,T⟩
  simp only [step, relabel, relabelCfg, Equiv.symm_apply_apply]
  cases T 0
  · cases (M q).1 <;> rfl
  · cases (M q).2 <;> rfl

theorem relabel_run (π : Equiv.Perm State) (M : Machine) (c : Cfg) (t : ℕ) :
    run (relabel π M) (relabelCfg π c) t = (run M c t).map (relabelCfg π) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change (run (relabel π M) (relabelCfg π c) t).bind (step (relabel π M)) =
      ((run M c t).bind (step M)).map (relabelCfg π)
    rw [ih]
    cases run M c t with
    | none => rfl
    | some d => exact relabel_step π M d

theorem relabel_reach (π : Equiv.Perm State) {M : Machine} {c d : Cfg}
    (h : ReachPos M c d) :
    ReachPos (relabel π M) (relabelCfg π c) (relabelCfg π d) := by
  obtain ⟨t,ht,e⟩ := h
  exact ⟨t, ht, by rw [relabel_run, e, Option.map_some]⟩

theorem finishAt (M : Machine) (start entry stop : State) (hne : entry ≠ stop)
    (hboot : ReachPos M (blank start) (pair entry 2 2))
    (hpairs : PairRules M entry)
    (hexit : ∀ q : ℕ, 2 ≤ q → ReachPos M (pair entry 1 q) (output stop (q + 1)))
    (hhalt : ∀ n : ℕ, step M (output stop n) = none) :
    ∃ (T : Machine) (e s : State), e ≠ s ∧
      ReachPos T (blank 0) (pair e 2 2) ∧ PairRules T e ∧
      (∀ q : ℕ, 2 ≤ q → ReachPos T (pair e 1 q) (output s (q + 1))) ∧
      ∀ n : ℕ, step T (output s n) = none := by
  let π : Equiv.Perm State := Equiv.swap start 0
  have hs : π start = 0 := Equiv.swap_apply_left _ _
  refine finish (relabel π M) (π entry) (π stop) (π.injective.ne hne) ?_ ?_ ?_ ?_
  · have h := relabel_reach π hboot
    change ReachPos _ (blank (π start)) (pair (π entry) 2 2) at h
    rw [hs] at h
    exact h
  · intro p q hp hq
    obtain ⟨yes,no⟩ := hpairs p q hp hq
    exact ⟨fun h => relabel_reach π (yes h), fun h => relabel_reach π (no h)⟩
  · exact fun q hq => relabel_reach π (hexit q hq)
  · intro n
    change step (relabel π M) (relabelCfg π (output stop n)) = none
    rw [relabel_step, hhalt]
    rfl

end TMBridge
