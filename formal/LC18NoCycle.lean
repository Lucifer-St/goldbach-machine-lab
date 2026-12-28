import LC18Order

/- A consequence of the strict TmGoldbach18BehaviorChallenge contract.
Uses TMBridge for the frozen integer-tape definitions and LC18Order.join.
No assumption about the truth or falsity of Goldbach is needed. -/
namespace LC18NoCycle
open TMBridge
open LC18Order (join)

def UnitLaw (M : Machine) (e s : State) : Prop :=
  ∀ q, 2 ≤ q → ReachPos M (pair e 1 q) (output s (q+1))
def StopLaw (M : Machine) (s : State) : Prop :=
  ∀ n, step M (output s n) = none

variable {M : Machine} {e s : State} {x y z : Cfg} {i j : ℕ}

theorem splice (h : run M x i = some y) (t : ℕ) :
    run M x (i+t) = run M y t := by
  induction t with
  | zero => exact h
  | succ t ih =>
    change (run M x (i+t)).bind (step M) = (run M y t).bind (step M)
    rw [ih]

private theorem terminal (h : step M y = none) (t : ℕ) :
    run M y (t+1) = none := by
  induction t with
  | zero => exact h
  | succ t ih =>
    change (run M y (t+1)).bind (step M) = none
    rw [ih]
    rfl

private theorem laterImpossible (hit : run M x i = some y) (stop : step M y = none)
    (alive : run M x j = some z) : j ≤ i := by
  by_contra h
  rw [show j = i + (j-i-1+1) by omega, splice hit, terminal stop] at alive
  contradiction

private theorem noHalt (a : run M x i = some z) (b : run M x j = some z)
    (lt : i < j) (last : ReachPos M x y) (stop : step M y = none) : False := by
  obtain ⟨t,_,endpt⟩ := last
  have le := laterImpossible endpt stop b
  have tail := splice a (t-i)
  rw [show i+(t-i) = t by omega,endpt] at tail
  have over := laterImpossible endpt stop ((splice b (t-i)).trans tail.symm)
  omega

/- Infinite time gives no additional configurations once a configuration
has repeated. This part applies to any deterministic machine. -/
private theorem earlier (a : run M x i = some z) (b : run M x j = some z)
    (lt : i < j) (t : ℕ) : ∃ u, u < j ∧ run M x t = run M x u := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases small : t < j
    · exact ⟨t,small,rfl⟩
    obtain ⟨u,hu,h⟩ := ih (i+(t-j)) (by omega)
    rw [splice a] at h
    refine ⟨u,hu,?_⟩
    exact (show run M x t = run M z (t-j) by
      simpa only [show j+(t-j) = t by omega] using splice b (t-j)).trans h

private theorem sizeLE {p q v w : ℕ} (h : pair e p q = pair e v w) : p+q ≤ v+w := by
  by_contra wrong
  let u : ℤ := (p:ℤ)+q+2
  have bit := congrArg (fun c : Cfg => c.2 u) h
  change decide ((0 ≤ u ∧ u ≤ (p : ℤ)) ∨ ((p:ℤ)+2 ≤ u ∧ u ≤ (p:ℤ)+q+2)) =
    decide ((0 ≤ u ∧ u ≤ (v : ℤ)) ∨ ((v:ℤ)+2 ≤ u ∧ u ≤ (v:ℤ)+w+2)) at bit
  rw [decide_eq_true (by dsimp [u]; omega),decide_eq_false (by dsimp [u]; omega)] at bit
  contradiction

private theorem finiteSizes (M : Machine) (x : Cfg) (e : State) (j : ℕ) :
    ∃ cap : ℕ, ∀ i, i < j → ∀ p q, run M x i = some (pair e p q) → p+q ≤ cap := by
  induction j with
  | zero => exact ⟨0,fun i h => by omega⟩
  | succ j ih =>
    obtain ⟨cap,b⟩ := ih
    by_cases seen : ∃ v w, run M x j = some (pair e v w)
    · obtain ⟨v,w,hit⟩ := seen
      refine ⟨cap+v+w,?_⟩
      intro i hi p q h
      by_cases lt : i < j
      · have := b i lt p q h
        omega
      have eq : i=j := by omega
      subst i
      have := sizeLE (Option.some.inj (h.symm.trans hit))
      omega
    · refine ⟨cap,?_⟩
      intro i hi p q h
      by_cases lt : i < j
      · exact b i lt p q h
      have eq : i=j := by omega
      subst i
      exact (seen ⟨p,q,h⟩).elim

theorem layer (laws : PairRules M e) (unit : UnitLaw M e s)
    (p q : ℕ) (hp : 1 ≤ p) (hq : 2 ≤ q) :
    ReachPos M (pair e p q) (output s (p+q)) ∨
    ReachPos M (pair e p q) (pair e (p+q) 2) := by
  induction p using Nat.strongRecOn generalizing q with
  | ind p ih =>
    by_cases base : p=1
    · subst p
      rw [Nat.add_comm 1 q]
      exact Or.inl (unit q hq)
    have rule := laws p q (by omega) hq
    by_cases primes : Nat.Prime p ∧ Nat.Prime q
    · exact Or.inr (rule.1 primes)
    have below := ih (p-1) (by omega) (q+1) (by omega) (by omega)
    rw [show p-1+(q+1)=p+q by omega] at below
    exact below.imp (join (rule.2 primes)) (join (rule.2 primes))

theorem beyond (laws : PairRules M e) (unit : UnitLaw M e s)
    (p q : ℕ) (hp : 1 ≤ p) (hq : 2 ≤ q) (r : ℕ) :
    (∃ n, ReachPos M (pair e p q) (output s n)) ∨
    ReachPos M (pair e p q) (pair e (p+q+2*r) 2) := by
  induction r with
  | zero =>
    rcases layer laws unit p q hp hq with hit | pass
    · exact Or.inl ⟨_,hit⟩
    · exact Or.inr pass
  | succ r ih =>
    rcases ih with hit | pass
    · exact Or.inl hit
    rcases layer laws unit (p+q+2*r) 2 (by omega) (by decide) with out | go
    · exact Or.inl ⟨_,join pass out⟩
    · rw [show p+q+2*(r+1)=p+q+2*r+2 by omega]
      exact Or.inr (join pass go)

theorem noRepeat (laws : PairRules M e) (unit : UnitLaw M e s) (halt : StopLaw M s)
    (p q : ℕ) (hp : 1 ≤ p) (hq : 2 ≤ q)
    (a : run M (pair e p q) i = some z) (b : run M (pair e p q) j = some z) :
    i = j := by
  have ban : ∀ m n, run M (pair e p q) m = some z →
      run M (pair e p q) n = some z → m < n → False := by
    intro m n h k lt
    obtain ⟨cap,limit⟩ := finiteSizes M (pair e p q) e n
    rcases beyond laws unit p q hp hq cap with ⟨v,out⟩ | ⟨t,_,u⟩
    · exact noHalt h k lt out (halt v)
    · obtain ⟨v,hv,past⟩ := earlier h k lt t
      have bad := limit v hv _ _ (past.symm.trans u)
      omega
  exact Nat.le_antisymm (Nat.le_of_not_gt (ban j i b a)) (Nat.le_of_not_gt (ban i j a b))

theorem forcedDelay (laws : PairRules M e) (unit : UnitLaw M e s) (halt : StopLaw M s)
    (p q : ℕ) (hp : 1 ≤ p) (hq : 2 ≤ q)
    (target : ReachPos M (pair e p q) y)
    (a : run M (pair e p q) i = some z) (b : run M y j = some z) :
    j < i ∧ run M (pair e p q) (i-j) = some y := by
  obtain ⟨r,hr,hit⟩ := target
  have eq := noRepeat laws unit halt p q hp hq a ((splice hit j).trans b)
  rw [show i-j = r by omega]
  exact ⟨by omega,hit⟩

theorem prejoin (laws : PairRules M e) (unit : UnitLaw M e s) (halt : StopLaw M s)
    (p q : ℕ) (hp : 1 ≤ p) (hq : 2 ≤ q)
    (goal : ReachPos M (pair e p q) x) (later : ReachPos M x y)
    (a : run M (pair e p q) i = some z) (b : run M y j = some z) :
    ∃ u, u < i ∧ run M (pair e p q) u = some x := by
  obtain ⟨r,hr,hit⟩ := later
  have ⟨lt,atX⟩ := forcedDelay laws unit halt p q hp hq goal a ((splice hit j).trans b)
  exact ⟨_,by omega,atX⟩

theorem result : ∀ (T : Machine) (entry stop : State), PairRules T entry →
    UnitLaw T entry stop → StopLaw T stop →
    ∀ p q, 1 ≤ p → 2 ≤ q →
      (∀ r, (∃ n, ReachPos T (pair entry p q) (output stop n)) ∨
        ReachPos T (pair entry p q) (pair entry (p+q+2*r) 2)) ∧
      (∀ (z : Cfg) (i j : ℕ), run T (pair entry p q) i = some z →
        run T (pair entry p q) j = some z → i=j) ∧
      (∀ (y z : Cfg) (i j : ℕ), ReachPos T (pair entry p q) y →
        run T (pair entry p q) i = some z → run T y j = some z →
        j < i ∧ run T (pair entry p q) (i-j) = some y) ∧
      (∀ (x y z : Cfg) (i j : ℕ), ReachPos T (pair entry p q) x → ReachPos T x y →
        run T (pair entry p q) i = some z → run T y j = some z →
        ∃ u, u < i ∧ run T (pair entry p q) u = some x) := by
  intro T e s laws unit halt p q hp hq
  exact ⟨beyond laws unit p q hp hq,fun _ _ _ => noRepeat laws unit halt p q hp hq,
    fun _ _ _ _ => forcedDelay laws unit halt p q hp hq,
    fun _ _ _ _ _ => prejoin laws unit halt p q hp hq⟩

#print axioms result
end LC18NoCycle

