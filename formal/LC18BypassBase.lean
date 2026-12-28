import LC18NoCycle
import Mathlib.Data.Fin.VecNotation

/- Local certificate tools for the archived TmGoldbach18BehaviorChallenge.
TMBridge supplies the exact integer-tape semantics and its packed simulation.
See that source for attribution to Teruhashisama with Gemini-neon assistance
in Google DeepMind Cryptids. Reuse LC18NoCycle and LC18Order for strict
positive-time obligations. No empirical bound on the length of a run is used. -/
namespace LC18Bypass
open TMBridge
open LC18NoCycle (splice UnitLaw StopLaw)

def word (p q : ℕ) : Packed :=
  (11,0, (2^(p+q+3)-1) ^^^ 2^(p+1))

theorem view (p q : ℕ) : unpack (word p q) = pair 11 p q := by
  refine Prod.ext rfl (funext fun i => ?_)
  cases i with
  | negSucc n =>
    change (0:ℕ).testBit n = decide _
    rw [Nat.zero_testBit]
    exact (decide_eq_false (by omega)).symm
  | ofNat n =>
    change ((2^(p+q+3)-1) ^^^ (2^(p+1):ℕ)).testBit n =
      decide ((0 ≤ (n:ℤ) ∧ (n:ℤ) ≤ p) ∨ ((p:ℤ)+2 ≤ n ∧ (n:ℤ) ≤ (p:ℤ)+q+2))
    rw [Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.testBit_two_pow]
    by_cases short : n < p+q+3
    · rw [decide_eq_true short]
      by_cases h : p+1=n
      · subst n
        rw [decide_eq_false (by omega : ¬ ((0 ≤ ((p+1:ℕ):ℤ) ∧ ((p+1:ℕ):ℤ) ≤ p) ∨
            ((p:ℤ)+2 ≤ ((p+1:ℕ):ℤ) ∧ ((p+1:ℕ):ℤ) ≤ (p:ℤ)+q+2)))]
        simp
      · rw [decide_eq_true (by omega : (0 ≤ (n:ℤ) ∧ (n:ℤ) ≤ p) ∨
            ((p:ℤ)+2 ≤ n ∧ (n:ℤ) ≤ (p:ℤ)+q+2))]
        simp [h]
    · rw [decide_eq_false (by omega : ¬ ((0 ≤ (n:ℤ) ∧ (n:ℤ) ≤ p) ∨
            ((p:ℤ)+2 ≤ n ∧ (n:ℤ) ≤ (p:ℤ)+q+2)))]
      simp [short, show p+1≠n by omega]

theorem unpack_injective : Function.Injective unpack := by
  rintro ⟨s,l,r⟩ ⟨t,u,v⟩ h
  refine Prod.ext (congrArg (fun c : Cfg => c.1) h) (Prod.ext ?_ ?_)
  · exact Nat.eq_of_testBit_eq (fun i => congrArg (fun c : Cfg => c.2 (.negSucc i)) h)
  · exact Nat.eq_of_testBit_eq (fun i => congrArg (fun c : Cfg => c.2 (.ofNat i)) h)

variable {M : Machine} {p q a b n t i j : ℕ} {x y z : Packed}

theorem sound (h : packedRun M x i = some y) :
    run M (unpack x) i = some (unpack y) := by
  rw [← packedRun_ok,h]
  rfl

theorem complete (h : run M (unpack x) i = some (unpack y)) :
    packedRun M x i = some y := by
  rw [← packedRun_ok] at h
  cases hv : packedRun M x i with
  | none => rw [hv] at h; contradiction
  | some t =>
    rw [hv] at h
    exact congrArg some (unpack_injective (Option.some.inj h))

theorem start (h : packedRun M (word p q) i = some y) :
    run M (pair 11 p q) i = some (unpack y) := by
  simpa only [view] using sound h

structure Good (M : Machine) : Prop where
  rules : PairRules M 11
  unit : UnitLaw M 11 1
  stop : StopLaw M 1

def next (p q : ℕ) := if Nat.Prime p ∧ Nat.Prime q then (p+q,2) else (p-1,q+1)

def target (p q : ℕ) : Packed := word (next p q).1 (next p q).2

theorem must (g : Good M) (p q : ℕ) (hp : 2 ≤ p) (hq : 2 ≤ q) :
    ReachPos M (pair 11 p q) (pair 11 (next p q).1 (next p q).2) := by
  have h := g.rules p q hp hq
  unfold next
  split
  · exact h.1 (by assumption)
  · exact h.2 (by assumption)

theorem needed (g : Good M) (p q : ℕ) (hp : 2 ≤ p) (hq : 2 ≤ q) :
    ∃ t, 0 < t ∧ packedRun M (word p q) t = some (target p q) := by
  obtain ⟨t,pos,h⟩ := must g p q hp hq
  exact ⟨t,pos,complete (by rw [view,target,view]; exact h)⟩

theorem repeated (g : Good M) (p q i j : ℕ) (hp : 1 ≤ p) (hq : 2 ≤ q) (ne : i ≠ j)
    (x : Packed)
    (h : packedRun M (word p q) i = some x)
    (h' : packedRun M (word p q) j = some x) : False :=
  ne (LC18NoCycle.noRepeat g.rules g.unit g.stop p q hp hq (start h) (start h'))

/-- This checker tests every frame up to the failed transition. It is
deliberately agnostic about odd/even sums and about the final symbol. -/
def stopsBefore (M : Machine) (y : Packed) : ℕ → Packed → Bool
  | 0,x => x != y && (packedStep M x).isNone
  | k+1,x => x != y && match packedStep M x with
    | none => false
    | some z => stopsBefore M y k z

theorem runAfter {α : Type} (f : α → Option α) (x : α) (t : ℕ) :
    (Nat.rec (motive:=fun _ => Option α) (some x) (fun _ r => r.bind f) (t+1)) =
      (f x).bind (fun y =>
        Nat.rec (motive:=fun _ => Option α) (some y) (fun _ r => r.bind f) t) := by
  induction t with
  | zero => cases h : f x <;> simp [h]
  | succ t ih =>
    simp only at ih ⊢
    rw [ih,Option.bind_assoc]

theorem firstStep (M : Machine) (x : Packed) (t : ℕ) :
    packedRun M x (t+1) = (packedStep M x).bind (fun y => packedRun M y t) :=
  runAfter _ _ _

theorem dead (h : stopsBefore M y n x = true) (t : ℕ) :
    packedRun M x t ≠ some y := by
  induction n generalizing x t with
  | zero =>
    simp only [stopsBefore,Bool.and_eq_true,bne_iff_ne,Option.isNone_iff_eq_none] at h
    cases t with
    | zero => exact fun e => h.1 (Option.some.inj e)
    | succ t => rw [firstStep,h.2]; exact nofun
  | succ n ih =>
    simp only [stopsBefore,Bool.and_eq_true,bne_iff_ne] at h
    cases t with
    | zero => exact fun e => h.1 (Option.some.inj e)
    | succ t =>
      rw [firstStep]
      cases hz : packedStep M x with
      | none => exact nofun
      | some z =>
        rw [hz] at h
        exact ih h.2 _

theorem rejectDead (g : Good M) (p q n : ℕ) (hp : 2 ≤ p) (hq : 2 ≤ q)
    (h : stopsBefore M (target p q) n (word p q) = true) : False := by
  obtain ⟨t,_,hh⟩ := needed g p q hp hq
  exact dead h t hh

/-- Arithmetic obligations sufficient to force one specific terminal
output. Fuel is a bound on the number of pair obligations, not time. -/
def leads (n : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0,p,q => decide (p=1 ∧ 2 ≤ q ∧ q+1=n)
  | k+1,p,q => if p=1 then decide (2 ≤ q ∧ q+1=n) else
    decide (2 ≤ p ∧ 2 ≤ q) && leads n k (next p q).1 (next p q).2

theorem terminal (g : Good M) (p q n k : ℕ) (h : leads n k p q = true) :
    ReachPos M (pair 11 p q) (output 1 n) := by
  induction k generalizing p q with
  | zero =>
    simp only [leads,decide_eq_true_eq] at h
    obtain ⟨rfl,hq,rfl⟩ := h
    exact g.unit q hq
  | succ k ih =>
    rw [leads] at h
    split at h
    · subst p
      simp only [decide_eq_true_eq] at h
      rw [← h.2]
      exact g.unit q h.1
    · simp only [Bool.and_eq_true,decide_eq_true_eq] at h
      exact LC18Order.join (must g p q h.1.1 h.1.2) (ih _ _ h.2)

theorem tailRun {u v w : Cfg} (last : run M u t = some v) (halt : step M v = none)
    (atX : run M u i = some w) : i ≤ t ∧ run M w (t-i) = some v := by
  have le : i ≤ t := by
    by_contra bad
    have noneAfter (r : ℕ) : run M v (r+1) = none := by
      induction r with
      | zero => exact halt
      | succ r ih =>
        change (run M v (r+1)).bind (step M) = none
        rw [ih]; rfl
    rw [show i=t+(i-t-1+1) by omega, splice last,noneAfter] at atX
    contradiction
  rw [← splice atX, Nat.add_sub_of_le le]
  exact ⟨le,last⟩

private theorem outLe {a b : ℕ} (h : output 1 a = output 1 b) : a ≤ b := by
  by_contra bad
  have e := congrArg (fun c : Cfg => c.2 a) h
  change decide ((a:ℤ) = -1 ∨ (1 ≤ (a:ℤ) ∧ (a:ℤ) ≤ a)) =
      decide ((a:ℤ) = -1 ∨ (1 ≤ (a:ℤ) ∧ (a:ℤ) ≤ b)) at e
  rw [decide_eq_true (by omega),decide_eq_false (by omega)] at e
  contradiction

theorem uniqueEnd (g : Good M) {u : Cfg}
    (ha : run M u i = some (output 1 a)) (hb : run M u j = some (output 1 b)) :
    a=b := by
  have le := (tailRun ha (g.stop _) hb).1
  have ge := (tailRun hb (g.stop _) ha).1
  rw [show i=j by omega] at ha
  have e := Option.some.inj (ha.symm.trans hb)
  exact Nat.le_antisymm (outLe e) (outLe e.symm)

/-- As in the parity argument of LC18ParityPr, the obligations are
followed by induction on the remaining time to a given stop. -/
theorem parity (g : Good M) (p q n t : ℕ) (hp : 1 ≤ p) (hq : 2 ≤ q)
    (last : run M (pair 11 p q) t = some (output 1 n)) :
    (p+q) % 2 = n % 2 := by
  induction t using Nat.strongRecOn generalizing p q with
  | ind t ih =>
    by_cases base : p=1
    · subst p
      obtain ⟨_,_,a⟩ := g.unit q hq
      have := uniqueEnd g last a
      omega
    obtain ⟨j,hj,hit⟩ := must g p q (by omega) hq
    obtain ⟨le,z⟩ := tailRun last (g.stop _) hit
    unfold next at z
    split at z
    · have := ih (t-j) (by omega) (p+q) 2 (by omega) (by decide) z
      omega
    · have := ih (t-j) (by omega) (p-1) (q+1) (by omega) (by omega) z
      omega

theorem diverge (g : Good M) (p q i a b j n : ℕ) (c : Packed)
    (run1 : packedRun M (word p q) i = some c)
    (run2 : packedRun M (word a b) j = some c)
    (final : leads n 24 p q = true)
    (ha : 1 ≤ a) (hb : 2 ≤ b)
    (other : (a+b) % 2 ≠ n % 2 ∨ ∃ k, leads k 24 a b = true ∧ k ≠ n) :
    False := by
  obtain ⟨t,_,last⟩ := terminal g p q n 24 final
  have tail := (tailRun last (g.stop _) (start run1)).2
  rw [← splice (start run2)] at tail
  rcases other with bad | ⟨k,h,ne⟩
  · exact bad (parity g a b n _ ha hb tail)
  · obtain ⟨_,_,last2⟩ := terminal g a b k 24 h
    exact ne (uniqueEnd g last2 tail)

end LC18Bypass

