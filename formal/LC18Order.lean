import TMBridge

/- The issued semantics ask for a positive number of steps to the specified
configuration. An intermediate pair is allowed. This file uses the Boolean
semantics in TMBridge, including its attribution, and the run-addition
argument from the local LC18AExit.join. No particular transition table,
halting assumption, parity restriction or Goldbach conjecture is used. -/
namespace LC18Order
open TMBridge

def Both (p q : ℕ) : Prop := Nat.Prime p ∧ Nat.Prime q

/-- A prime decomposition of this sum at or to the left of p. -/
def Covered (p q : ℕ) : Prop :=
  ∃ a b : ℕ, a ≤ p ∧ a + b = p + q ∧ Both a b

/-- Strict inequality is essential here, in particular for (2,2). -/
def Earlier (p q : ℕ) : Prop :=
  ∃ a b : ℕ, a < p ∧ a + b = p + q ∧ Both a b

def Down (M : Machine) (e : State) (p q : ℕ) : Prop :=
  ReachPos M (pair e p q) (pair e (p - 1) (q + 1))

def Merge (M : Machine) (e : State) (p q : ℕ) : Prop :=
  ReachPos M (pair e p q) (pair e (p + q) 2)

def NonPP (M : Machine) (e : State) : Prop :=
  ∀ p q : ℕ, 2 ≤ p → 2 ≤ q → ¬ Both p q → Down M e p q

/-- An alternative to a merge may skip several pairs. The jump must
keep some prime decomposition at or to the left of the new position. -/
def Jump (M : Machine) (e : State) (p q : ℕ) : Prop :=
  ∃ a b : ℕ, a < p ∧ a + b = p + q ∧ Covered a b ∧
    ReachPos M (pair e p q) (pair e a b)

variable {M : Machine} {e : State}

theorem join {x y z : Cfg} (a : ReachPos M x y) (b : ReachPos M y z) :
    ReachPos M x z := by
  obtain ⟨i,hi,first⟩ := a
  obtain ⟨j,_,last⟩ := b
  have add : ∀ t, run M x (i+t) = run M y t := by
    intro t
    induction t with
    | zero => exact first
    | succ t ih =>
      change (run M x (i+t)).bind (step M) = (run M y t).bind (step M)
      rw [ih]
  exact ⟨i+j,by omega,(add j).trans last⟩

theorem earlier_of_gt {p q : ℕ} (both : Both p q) (gt : q < p) : Earlier p q :=
  ⟨q,p,gt,Nat.add_comm q p,both.2,both.1⟩

theorem downJump {p q : ℕ} (early : Earlier p q) (down : Down M e p q) :
    Jump M e p q := by
  obtain ⟨a,b,lt,sum,pr⟩ := early
  exact ⟨p-1,q+1,by omega,by omega,⟨a,b,by omega,by omega,pr⟩,down⟩

/-- The result holds even when the current pair is not itself prime. -/
theorem mergeCovered (bad : NonPP M e)
    (route : ∀ p q, Both p q → Merge M e p q ∨ Jump M e p q)
    (p q : ℕ) (hq : 2 ≤ q) (cov : Covered p q) : Merge M e p q := by
  induction p using Nat.strongRecOn generalizing q with
  | ind p ih =>
    have go : Merge M e p q ∨ Jump M e p q := by
      by_cases h : Both p q
      · exact route p q h
      obtain ⟨a,b,le,sum,pr⟩ := cov
      have ha := pr.1.two_le
      have lt : a < p := by
        by_contra fail
        have ap : a = p := by omega
        have bq : b = q := by omega
        exact h (ap ▸ bq ▸ pr)
      exact Or.inr (downJump ⟨a,b,lt,sum,pr⟩ (bad p q (by omega) hq h))
    rcases go with done | ⟨a,b,lt,sum,left,step1⟩
    · exact done
    have tail := ih a lt b (by omega) left
    unfold Merge at tail
    rw [sum] at tail
    exact join step1 tail

theorem ofJump (bad : NonPP M e)
    (route : ∀ p q, Both p q → Merge M e p q ∨ Jump M e p q) :
    PairRules M e := by
  intro p q hp hq
  exact ⟨fun h => mergeCovered bad route p q hq ⟨p,q,le_rfl,rfl,h⟩,bad p q hp hq⟩

/-- The minimum witness for each sum has to merge. Every later prime
pair can independently merge or take one descent. -/
theorem ofMinimum (bad : NonPP M e)
    (least : ∀ p q, Both p q → ¬ Earlier p q → Merge M e p q)
    (later : ∀ p q, Both p q → Earlier p q → Merge M e p q ∨ Down M e p q) :
    PairRules M e := by
  apply ofJump bad
  intro p q both
  by_cases h : Earlier p q
  · exact (later p q both h).imp_right (downJump h)
  · exact Or.inl (least p q both h)

theorem minimum_iff : PairRules M e ↔
    NonPP M e ∧
    (∀ p q, Both p q → ¬ Earlier p q → Merge M e p q) ∧
    (∀ p q, Both p q → Earlier p q → Merge M e p q ∨ Down M e p q) := by
  constructor
  · intro rules
    have merge (p q) (h : Both p q) : Merge M e p q :=
      (rules p q h.1.two_le h.2.two_le).1 h
    exact ⟨fun p q hp hq => (rules p q hp hq).2,
      fun p q h _ => merge p q h,fun p q h _ => Or.inl (merge p q h)⟩
  · rintro ⟨bad,least,later⟩
    exact ofMinimum bad least later

theorem covered_iff : PairRules M e ↔
    NonPP M e ∧ (∀ p q, 2 ≤ q → Covered p q → Merge M e p q) := by
  constructor
  · intro rules
    have bad : NonPP M e := fun p q hp hq => (rules p q hp hq).2
    exact ⟨bad,mergeCovered bad (fun p q h =>
      Or.inl ((rules p q h.1.two_le h.2.two_le).1 h))⟩
  · rintro ⟨bad,merge⟩ p q hp hq
    exact ⟨fun h => merge p q hq ⟨p,q,le_rfl,rfl,h⟩,bad p q hp hq⟩

/-- For a classifier, false negatives with an earlier witness are harmless. -/
theorem ofClassifier (accept : ℕ → ℕ → Prop)
    (sound : ∀ p q, 2 ≤ p → 2 ≤ q → accept p q → Both p q)
    (minimum : ∀ p q, Both p q → ¬ Earlier p q → accept p q)
    (yes : ∀ p q, 2 ≤ p → 2 ≤ q → accept p q → Merge M e p q)
    (no : ∀ p q, 2 ≤ p → 2 ≤ q → ¬ accept p q → Down M e p q) :
    PairRules M e := by
  apply ofMinimum
  · exact fun p q hp hq h => no p q hp hq (fun a => h (sound p q hp hq a))
  · exact fun p q h x => yes p q h.1.two_le h.2.two_le (minimum p q h x)
  · intro p q h _
    by_cases a : accept p q
    · exact Or.inl (yes p q h.1.two_le h.2.two_le a)
    · exact Or.inr (no p q h.1.two_le h.2.two_le a)

/-- Swapping provides a strictly earlier witness exactly in the p > q
branch. In particular the diagonal stays on the ordered side. -/
theorem ofOrdered (bad : NonPP M e)
    (ordered : ∀ p q, Both p q → p ≤ q → Merge M e p q)
    (reverse : ∀ p q, Both p q → q < p → Merge M e p q ∨ Down M e p q) :
    PairRules M e := by
  apply ofMinimum bad
  · intro p q h least
    exact ordered p q h (le_of_not_gt (fun lt => least (earlier_of_gt h lt)))
  · intro p q h _
    rcases le_or_gt p q with small | big
    · exact Or.inl (ordered p q h small)
    · exact reverse p q h big

theorem orderedDown
    (yes : ∀ p q, 2 ≤ p → 2 ≤ q → p ≤ q ∧ Both p q → Merge M e p q)
    (no : ∀ p q, 2 ≤ p → 2 ≤ q → ¬ (p ≤ q ∧ Both p q) → Down M e p q) :
    PairRules M e := by
  apply ofClassifier (fun p q => p ≤ q ∧ Both p q) _ _ yes no
  · exact fun _ _ _ _ h => h.2
  · exact fun _ _ h least => ⟨le_of_not_gt (fun lt => least (earlier_of_gt h lt)),h⟩

theorem result : ∀ (T : Machine) (s : State),
    (PairRules T s ↔ NonPP T s ∧
      (∀ p q, Both p q → ¬ Earlier p q → Merge T s p q) ∧
      (∀ p q, Both p q → Earlier p q → Merge T s p q ∨ Down T s p q)) ∧
    (PairRules T s ↔ NonPP T s ∧
      (∀ p q, 2 ≤ q → Covered p q → Merge T s p q)) ∧
    (NonPP T s → (∀ p q, Both p q → Merge T s p q ∨ Jump T s p q) → PairRules T s) ∧
    (NonPP T s → (∀ p q, Both p q → p ≤ q → Merge T s p q) →
      (∀ p q, Both p q → q < p → Merge T s p q ∨ Down T s p q) → PairRules T s) ∧
    ((∀ p q, 2 ≤ p → 2 ≤ q → p ≤ q ∧ Both p q → Merge T s p q) →
      (∀ p q, 2 ≤ p → 2 ≤ q → ¬ (p ≤ q ∧ Both p q) → Down T s p q) → PairRules T s) ∧
    (∀ accept : ℕ → ℕ → Prop,
      (∀ p q, 2 ≤ p → 2 ≤ q → accept p q → Both p q) →
      (∀ p q, Both p q → ¬ Earlier p q → accept p q) →
      (∀ p q, 2 ≤ p → 2 ≤ q → accept p q → Merge T s p q) →
      (∀ p q, 2 ≤ p → 2 ≤ q → ¬ accept p q → Down T s p q) → PairRules T s) := by
  intro T s
  exact ⟨minimum_iff,covered_iff,ofJump,ofOrdered,orderedDown,ofClassifier⟩

#print axioms result
end LC18Order
