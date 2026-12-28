import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Algebra.Group.Even

/- A machine-independent search proof for the blank-tape challenges.
The step function and the condition "bad" below follow the issued
TmGoldbach13BlankSearch through TmGoldbach17BlankSearch statements.
The diagonal argument uses the local positive-time pair formulation
of LC18Order. No assumption about Goldbach or about injectivity of
the encoding is used. -/
namespace Macro

def bad (n : ℕ) : Prop :=
  4 ≤ n ∧ Even n ∧ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → p + q ≠ n

variable {α : Type}

def run (step : α → Option α) (x : α) (t : ℕ) : Option α :=
  Nat.rec (motive := fun _ => Option α) (some x)
    (fun _ previous => previous.bind step) t

def Pos (step : α → Option α) (x y : α) : Prop :=
  ∃ t : ℕ, 0 < t ∧ run step x t = some y

def haltAt (step : α → Option α) (x : α) (t : ℕ) : Prop :=
  ∃ c : α, run step x t = some c ∧ step c = none

def Goal (step : α → Option α) (x : α) : Prop :=
  ((∃ t : ℕ, haltAt step x t) ↔ (∃ n : ℕ, bad n)) ∧
  (∀ t : ℕ, haltAt step x t → ∃ n : ℕ, bad n ∧ n ≤ 2 * t + 4)

variable {step : α → Option α} {x y z : α} {i j : ℕ}

theorem splice (h : run step x i = some y) (j : ℕ) :
    run step x (i+j) = run step y j := by
  induction j with
  | zero => exact h
  | succ j ih =>
    change (run step x (i+j)).bind step = (run step y j).bind step
    rw [ih]

theorem via (h : Pos step x y) (g : Pos step y z) : Pos step x z := by
  obtain ⟨r,hr,u⟩ := h
  obtain ⟨s,_,v⟩ := g
  exact ⟨r+s,by omega,(splice u s).trans v⟩

theorem haltAfter (h : run step x i = some y) (g : haltAt step y j) :
    haltAt step x (i+j) := by
  obtain ⟨c,hc,stop⟩ := g
  exact ⟨c,(splice h j).trans hc,stop⟩

theorem before (h : haltAt step x i) (g : run step x j = some y) : j ≤ i := by
  obtain ⟨c,hc,stop⟩ := h
  have gone (k : ℕ) : run step c (k+1) = none := by
    induction k with
    | zero => exact stop
    | succ k ih =>
      change (run step c (k+1)).bind step = none
      rw [ih]
      rfl
  by_contra impossible
  rw [show j=i+(j-i-1+1) by omega,splice hc,gone] at g
  contradiction

/-- A complete diagonal either halts on a counterexample or takes
at least one actual move to reach the next diagonal. -/
def Stages (step : α → Option α) (S : ℕ → α) : Prop :=
  ∀ n, 4 ≤ n → Even n →
    (bad n ∧ ∃ t, haltAt step (S n) t) ∨
    (¬ bad n ∧ Pos step (S n) (S (n+2)))

/-- An arbitrary number of stages can be examined. Each completed
successful stage accounts for at least one machine step. -/
theorem inspect {S : ℕ → α} (seed : run step x i = some (S 4))
    (stages : Stages step S) (r : ℕ) :
    (∃ n, bad n ∧ n < 2*r+4 ∧ ∃ t, haltAt step x t) ∨
    (∃ t, i+r ≤ t ∧ run step x t = some (S (2*r+4))) := by
  induction r with
  | zero => exact Or.inr ⟨i,le_rfl,seed⟩
  | succ r ih =>
    rcases ih with ⟨n,b,lt,stop⟩ | ⟨t,ht,atS⟩
    · exact Or.inl ⟨n,b,by omega,stop⟩
    rcases stages (2*r+4) (by omega) ⟨r+2,by omega⟩ with ⟨b,j,h⟩ | ⟨_,j,hj,g⟩
    · exact Or.inl ⟨_,b,by omega,t+j,haltAfter atS h⟩
    · rw [show 2*(r+1)+4=2*r+4+2 by omega]
      exact Or.inr ⟨t+j,by omega,(splice atS j).trans g⟩

theorem quantitative {S : ℕ → α} (seed : run step x i = some (S 4))
    (stages : Stages step S) (t : ℕ) (stop : haltAt step x t) :
    ∃ n, bad n ∧ n + 2*i ≤ 2*t+4 := by
  have hi := before stop seed
  rcases inspect seed stages (t-i+1) with ⟨n,b,lt,_⟩ | ⟨s,le,alive⟩
  · obtain ⟨a,eq⟩ := b.2.1
    exact ⟨n,b,by omega⟩
  · have := before stop alive
    omega

theorem solve {S : ℕ → α} (seed : run step x i = some (S 4))
    (stages : Stages step S) : Goal step x := by
  have bound (t : ℕ) (h : haltAt step x t) : ∃ n, bad n ∧ n ≤ 2*t+4 := by
    obtain ⟨n,b,le⟩ := quantitative seed stages t h
    exact ⟨n,b,by omega⟩
  refine ⟨⟨?_,?_⟩,bound⟩
  · rintro ⟨t,h⟩
    obtain ⟨n,b,_⟩ := bound t h
    exact ⟨n,b⟩
  · rintro ⟨n,b⟩
    obtain ⟨d,eq⟩ := b.2.1
    have hn := b.1
    rcases inspect seed stages (d-2) with ⟨_,_,_,stop⟩ | ⟨u,_,hit⟩
    · exact stop
    rw [show 2*(d-2)+4=n by omega] at hit
    rcases stages n hn b.2.1 with ⟨_,v,stop⟩ | ⟨notBad,_⟩
    · exact ⟨u+v,haltAfter hit stop⟩
    · exact (notBad b).elim

def Rules (step : α → Option α) (P : ℕ → ℕ → α) : Prop :=
  ∀ p q, 2 ≤ p → 2 ≤ q → Even (p+q) →
    (Nat.Prime p ∧ Nat.Prime q → Pos step (P p q) (P (p+q) 2)) ∧
    (¬ (Nat.Prime p ∧ Nat.Prime q) → Pos step (P p q) (P (p-1) (q+1)))

def Units (step : α → Option α) (P : ℕ → ℕ → α) : Prop :=
  ∀ q, 3 ≤ q → Even (1+q) → ∃ t, haltAt step (P 1 q) t

variable {P : ℕ → ℕ → α}

/-- Descending through the left summand exhausts a complete diagonal
at q = 2. The number of concrete steps between pairs may vary. -/
theorem diagonal (rules : Rules step P) (p q : ℕ) (hp : 2 ≤ p) (hq : 2 ≤ q)
    (ev : Even (p+q)) :
    (¬ bad (p+q) ∧ Pos step (P p q) (P (p+q) 2)) ∨
    ((∀ a b, Nat.Prime a → Nat.Prime b → a ≤ p → a+b ≠ p+q) ∧
      Pos step (P p q) (P 1 (p+q-1))) := by
  induction p using Nat.strongRecOn generalizing q with
  | ind p ih =>
    have r := rules p q hp hq ev
    by_cases both : Nat.Prime p ∧ Nat.Prime q
    · exact Or.inl ⟨fun h => h.2.2 p q both.1 both.2 rfl,r.1 both⟩
    have down := r.2 both
    have same : p-1+(q+1)=p+q := by omega
    have reject (a b : ℕ) (ha : Nat.Prime a) (hb : Nat.Prime b) (eq : a=p)
        (sum : a+b=p+q) : False := by
      have eb : b=q := by omega
      exact both ⟨eq ▸ ha,eb ▸ hb⟩
    by_cases two : p=2
    · refine Or.inr ⟨?_,?_⟩
      · intro a b ha hb le
        have := ha.two_le
        exact reject a b ha hb (by omega)
      · rw [show p+q-1=q+1 by omega]
        rw [show p-1=1 by omega] at down
        exact down
    have tail := ih (p-1) (by omega) (q+1) (by omega) (by omega) (same.symm ▸ ev)
    rw [same] at tail
    rcases tail with ⟨notBad,hit⟩ | ⟨all,hit⟩
    · exact Or.inl ⟨notBad,via down hit⟩
    · refine Or.inr ⟨?_,via down hit⟩
      intro a b ha hb le
      by_cases eq : a=p
      · exact reject a b ha hb eq
      · exact all a b ha hb (by omega)

theorem toStages (rules : Rules step P) (unit : Units step P) :
    Stages step (fun n => P (n-2) 2) := by
  intro n hn ev
  have sum : n-2+2=n := by omega
  have d := diagonal rules (n-2) 2 (by omega) (by decide) (sum.symm ▸ ev)
  rw [sum] at d
  rcases d with ⟨notBad,hit⟩ | ⟨all,hit⟩
  · exact Or.inr ⟨notBad,by simpa only [Nat.add_sub_cancel] using hit⟩
  · refine Or.inl ⟨⟨hn,ev,?_⟩,?_⟩
    · intro a b ha hb eq
      have := hb.two_le
      exact all a b ha hb (by omega) eq
    · obtain ⟨v,h⟩ := unit (n-1) (by omega) (by rw [show 1+(n-1)=n by omega]; exact ev)
      obtain ⟨u,_,go⟩ := hit
      exact ⟨u+v,haltAfter go h⟩

theorem bridge (boot : ∃ t, run step x t = some (P 2 2))
    (rules : Rules step P) (unit : Units step P) : Goal step x := by
  obtain ⟨t,h⟩ := boot
  exact solve (S:=fun n => P (n-2) 2) h (toStages rules unit)

theorem bridgePos (boot : Pos step x (P 2 2))
    (rules : Rules step P) (unit : Units step P) : Goal step x := by
  obtain ⟨t,_,h⟩ := boot
  exact bridge (P:=P) ⟨t,h⟩ rules unit

abbrev Config (k : ℕ) := Fin k × (ℤ → Bool)
abbrev Move (k : ℕ) := Bool × Bool × Fin k
abbrev Machine (k : ℕ) := Fin k → Option (Move k) × Option (Move k)

def stepTM {k : ℕ} (M : Machine k) (c : Config k) : Option (Config k) :=
  let row := M c.1
  ((if c.2 0 then row.2 else row.1)).map fun (bit, right, q) =>
    let displacement : ℤ := if right then 1 else -1
    (q, fun i =>
      let j := i + displacement
      if j = 0 then bit else c.2 j)

def initial (k : ℕ) [NeZero k] : Config k := (0, fun _ => false)

theorem finish {k : ℕ} [NeZero k] (M : Machine k) (P : ℕ → ℕ → Config k)
    (boot : Pos (stepTM M) (initial k) (P 2 2))
    (rules : Rules (stepTM M) P) (unit : Units (stepTM M) P) :
    ∃ T : Machine k, Goal (stepTM T) (initial k) :=
  ⟨M,bridgePos boot rules unit⟩

end Macro
