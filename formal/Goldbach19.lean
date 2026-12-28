import LC18TriProof
import Macro
import Mathlib.Data.Nat.Find

/- A single concrete machine starting in state A on an all-zero tape.
The two source developments use the same head-relative coordinates.
No state renumbering, tape conversion or change of step count is needed. -/

namespace Goldbach19
open LC18TriProof (table pair output)

/-- A transition in the pair proof is exactly a transition in the search proof. -/
theorem sameStep {k : ℕ} (M : Macro.Machine k) :
    Macro.stepTM M = LC18TriProof.flatStep M := rfl

theorem sameRun {k : ℕ} (M : Macro.Machine k) (x : Macro.Config k) (t : ℕ) :
    Macro.run (Macro.stepTM M) x t = LC18TriProof.run M x t := rfl

private abbrev P := pair (z := 19) 11
private abbrev step := Macro.stepTM table

theorem seed : Macro.run step (Macro.initial 19) 43 = some (P 2 2) :=
  LC18TriProof.boot43

theorem rules : Macro.Rules step P := by
  intro p q hp hq _
  exact LC18TriProof.pairs p q hp hq

theorem units : Macro.Units step P := by
  intro q _ _
  exact ⟨2, output 1 (q+1), LC18TriProof.twoSteps q, LC18TriProof.halt (q+1)⟩

/-- The fixed 19-state table halts from blank iff a Goldbach counterexample
exists. Every halt at time t gives a counterexample no larger than 2t + 4. -/
theorem result : Macro.Goal (Macro.stepTM table) (Macro.initial 19) :=
  Macro.bridge (P := P) ⟨43, seed⟩ rules units

/-- Charging the actual 43-step boot tightens the bound by 86. -/
theorem bound (t : ℕ)
    (h : Macro.haltAt (Macro.stepTM table) (Macro.initial 19) t) :
    ∃ n, Macro.bad n ∧ n + 86 ≤ 2*t + 4 :=
  Macro.quantitative (S := fun n => P (n-2) 2) seed (Macro.toStages rules units) t h


private def right (x : Macro.Config 19) (b : Bool) (s : Fin 19) : Macro.Config 19 :=
  (s, fun i => if i + 1 = 0 then b else x.2 (i+1))

private theorem gap {p q a b t : ℕ} (hp : 2 ≤ p) (ht : 0 < t)
    (h : Macro.run step (P p q) t = some (P a b)) : 4 ≤ t := by
  have read (i : ℤ) (hi : 0 ≤ i) (le : i ≤ 2) : (P p q).2 i = true := by
    apply decide_eq_true
    exact .inl ⟨hi, by omega⟩
  let x := right (P p q) false 2
  let y := right x true 1
  let z := right y true 3
  have s₁ : Macro.run step (P p q) 1 = some x := by
    change Macro.stepTM table (P p q) = _
    unfold Macro.stepTM
    rw [read 0 (by decide) (by decide)]
    rfl
  have s₂ : Macro.run step (P p q) 2 = some y := by
    refine (Macro.splice s₁ 1).trans ?_
    change Macro.stepTM table x = _
    unfold Macro.stepTM
    rw [show x.2 0 = true from read 1 (by decide) (by decide)]
    rfl
  have s₃ : Macro.run step (P p q) 3 = some z := by
    refine (Macro.splice s₂ 1).trans ?_
    change Macro.stepTM table y = _
    unfold Macro.stepTM
    rw [show y.2 0 = true from read 2 (by decide) (by decide)]
    rfl
  by_contra u
  have cases : t=1 ∨ t=2 ∨ t=3 := by omega
  rcases cases with rfl | rfl | rfl
  · exact (by decide : (2 : Fin 19) ≠ 11) (congrArg Prod.fst (Option.some.inj (s₁.symm.trans h)))
  · exact (by decide : (1 : Fin 19) ≠ 11) (congrArg Prod.fst (Option.some.inj (s₂.symm.trans h)))
  · exact (by decide : (3 : Fin 19) ≠ 11) (congrArg Prod.fst (Option.some.inj (s₃.symm.trans h)))


/-- Every earlier even number with a prime split takes at least four moves. -/
private theorem advance (r : ℕ) (good : ∀ m, m < 2*r+4 → ¬ Macro.bad m) :
    ∃ t, 43 + 4*r ≤ t ∧ Macro.run step (Macro.initial 19) t = some (P (2*r+2) 2) := by
  induction r with
  | zero => exact ⟨43, le_rfl, seed⟩
  | succ r ih =>
    obtain ⟨t,ht,x⟩ := ih (fun m hm => good m (by omega))
    have d := Macro.toStages rules units (2*r+4) (by omega) ⟨r+2, by omega⟩
    rcases d with ⟨bad,_⟩ | ⟨_,j,hj,y⟩
    · exact (good _ (by omega) bad).elim
    change Macro.run step (P (2*r+4-2) 2) j = some (P (2*r+4+2-2) 2) at y
    rw [show 2*r+4-2 = 2*r+2 by omega, show 2*r+4+2-2 = 2*(r+1)+2 by omega] at y
    have := gap (by omega) hj y
    exact ⟨t+j, by omega, (Macro.splice x j).trans y⟩

/-- The failing diagonal must descend all the way to the unit case.
The last two moves write the original sum in the specified output encoding. -/
private theorem descend (p q : ℕ) (hp : 1 ≤ p) (hq : 2 ≤ q) (bad : Macro.bad (p+q)) :
    ∃ t, 4*(p-1)+2 ≤ t ∧ Macro.run step (P p q) t = some (output 1 (p+q)) := by
  induction p using Nat.strongRecOn generalizing q with
  | ind p ih =>
    by_cases one : p = 1
    · subst p
      rw [Nat.add_comm 1 q]
      exact ⟨2, le_rfl, LC18TriProof.twoSteps q⟩
    have hp2 : 2 ≤ p := by omega
    have miss : ¬ (Nat.Prime p ∧ Nat.Prime q) := fun h => bad.2.2 p q h.1 h.2 rfl
    obtain ⟨t,ht,x⟩ := (LC18TriProof.pairs p q hp2 hq).2 miss
    have g := gap hp2 ht x
    have eq : p-1+(q+1) = p+q := by omega
    obtain ⟨j,hj,y⟩ := ih (p-1) (by omega) (q+1) (by omega) (by omega) (eq.symm ▸ bad)
    rw [eq] at y
    exact ⟨t+j, by omega, (Macro.splice (step:=step) x j).trans y⟩

/-- A halt writes the least Goldbach counterexample n and takes at least
6n + 25 actual transitions, including the 43-step boot and 2-step output. -/
theorem firstOutput (t : ℕ)
    (h : Macro.haltAt (Macro.stepTM table) (Macro.initial 19) t) :
    ∃ n, Macro.bad n ∧ (∀ m, m < n → ¬ Macro.bad m) ∧ 6*n+25 ≤ t ∧
      Macro.run (Macro.stepTM table) (Macro.initial 19) t = some (output 1 n) := by
  classical
  have ex := result.1.mp ⟨t,h⟩
  let n := Nat.find ex
  have bad : Macro.bad n := Nat.find_spec ex
  have first : ∀ m, m < n → ¬ Macro.bad m := fun _ lt => Nat.find_min ex lt
  obtain ⟨a,ea⟩ := bad.2.1
  have lower := bad.1
  let r := a-2
  have eq : 2*r+4=n := by unfold r; omega
  obtain ⟨i,hi,x⟩ := advance r (by rw [eq]; exact first)
  have eq' : 2*r+2+2=n := by omega
  obtain ⟨j,hj,y⟩ := descend (2*r+2) 2 (by omega) (by omega) (eq'.symm ▸ bad)
  rw [eq'] at y
  have hit := (Macro.splice x j).trans y
  have stop : Macro.haltAt step (Macro.initial 19) (i+j) :=
    ⟨_, hit, LC18TriProof.halt n⟩
  have time : t=i+j := le_antisymm (Macro.before stop h.choose_spec.1) (Macro.before h hit)
  exact ⟨n, bad, first, by omega, time.symm ▸ hit⟩

end Goldbach19
