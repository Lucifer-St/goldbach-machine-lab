import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod

/- Earliest possible cost of reserving an undefined cell.
   One moving trace on a blank, two-way infinite tape. The action records
   (write, moveRight). Undefined cells halt without a write.
   Open traces impose no condition after the final observed move. -/
namespace Sharp

abbrev Action := Bool × Bool
abbrev Word := ℕ → Bool × Action
abbrev Machine (n : ℕ) := Fin n → Bool → Option (Action × Fin n)

def Blank (w : Word) (len : ℕ) : Prop :=
  ∃ (head : ℕ → ℤ) (tape : ℕ → ℤ → Bool),
    head 0 = 0 ∧ (∀ x, tape 0 x = false) ∧
    ∀ i, i < len →
      (w i).1 = tape i (head i) ∧
      head (i+1) = head i + (if (w i).2.2 then 1 else -1) ∧
      ∀ x, tape (i+1) x = if x = head i then (w i).2.1 else tape i x

def Fits {n : ℕ} (M : Machine n) (s : ℕ → Fin n) (w : Word) (len : ℕ) : Prop :=
  ∀ i, i < len → M (s i) (w i).1 = some ((w i).2, s (i+1))

def Hole {n : ℕ} (M : Machine n) : Prop := ∃ a b, M a b = none

/-- Observing writes and moves suffices, since the initial tape is specified. -/
theorem determined {w v : Word} {len : ℕ} (a : Blank w len) (b : Blank v len)
    (same : ∀ i, i < len → (w i).2 = (v i).2) :
    ∀ i, i < len → w i = v i := by
  obtain ⟨h,T,h0,t0,x⟩ := a
  obtain ⟨g,U,g0,u0,y⟩ := b
  have config : ∀ i, i ≤ len → h i = g i ∧ ∀ z, T i z = U i z := by
    intro i
    induction i with
    | zero => exact fun _ => ⟨h0.trans g0.symm, fun z => (t0 z).trans (u0 z).symm⟩
    | succ i ih =>
      intro lt
      have l : i < len := by omega
      obtain ⟨hx,tx⟩ := ih (by omega)
      obtain ⟨_,hh,tt⟩ := x i l
      obtain ⟨_,gg,uu⟩ := y i l
      constructor
      · rw [hh, gg, hx, same i l]
      · intro z
        rw [tt, uu, hx, same i l, tx]
  intro i lt
  obtain ⟨hx,tx⟩ := config i (by omega)
  exact Prod.ext (by rw [(x i lt).1, (y i lt).1, hx, tx]) (same i lt)

/-- With fewer than 2k moves some table cell is untouched. -/
theorem shorter {k len : ℕ} {M : Machine k} {s : ℕ → Fin k} {w : Word}
    (fit : Fits M s w len) (lt : len < 2*k) :
    ∃ N : Machine k, Fits N s w len ∧ Hole N := by
  let uses : Fin len → Fin k × Bool := fun i => (s i, (w i).1)
  have miss : ¬ Function.Surjective uses := by
    intro surj
    have h := Fintype.card_le_of_surjective uses surj
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Fintype.card_fin] at h
    omega
  unfold Function.Surjective at miss
  obtain ⟨⟨a,b⟩,unused⟩ := Classical.not_forall.mp miss
  refine ⟨fun q r => if (q,r) = (a,b) then none else M q r, ?_, a,b, ite_eq_left rfl⟩
  intro i hi
  have ne : (s i,(w i).1) ≠ (a,b) := fun e => unused ⟨⟨i,hi⟩,e⟩
  exact (ite_eq_right ne).trans (fit i hi)

def act (k : ℕ) (b : Bool) (i : ℕ) : Action :=
  if b then (decide (i+1 < k), decide (k ≤ i+2))
  else (true, decide (i+1 < k))

def witness (k : ℕ) : Word := fun t =>
  if t < k then (false, act k false t) else (true, act k true (t-k))

/-- Write a solid block. Walk back to cell 0 and turn, then erase cell 1. -/
theorem physical {k : ℕ} (hk : 2 ≤ k) : Blank (witness k) (2*k) := by
  let H : ℕ → ℤ := fun t =>
    if t < k then t else if t+2 ≤ 2*k then 2*(k:ℤ)-2-t else (t:ℤ)+2-2*k
  let T : ℕ → ℤ → Bool := fun t x =>
    decide (0 ≤ x ∧ x < (k:ℤ) ∧ x < (t:ℤ) ∧ (t < 2*k ∨ x ≠ 1))
  refine ⟨H,T, by simp [H, show 0 < k by omega], ?_, ?_⟩
  · intro x
    simp only [T, decide_eq_false_iff_not]
    omega
  intro i lt
  have bits : ∀ a b : Bool, (a=true ↔ b=true) → a=b := by decide
  refine ⟨?_,?_,?_⟩
  · apply bits
    by_cases a : i < k <;> simp [witness,H,T,a]
    split_ifs <;> omega
  · by_cases a : i < k <;> simp [H,witness,act,a] <;> split_ifs <;> omega
  · intro x
    apply bits
    by_cases a : i < k <;> simp [H,T,witness,act,a] <;> (try split_ifs) <;> omega

/-- Use a k-cycle on both columns, leaving any rows beyond the cycle free. -/
theorem realize {n k : ℕ} (hk : 2 ≤ k) (le : k ≤ n) :
    ∃ (M : Machine n) (s : ℕ → Fin n), Fits M s (witness k) (2*k) ∧
      (k < n → Hole M) := by
  let q : ℕ → Fin n := fun t => ⟨t % k, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) le⟩
  let M : Machine n := fun a b =>
    if a.val < k then some (act k b a.val, q (a.val+1)) else none
  refine ⟨M,q,?_,?_⟩
  · intro i hi
    have h : (q i).val < k := Nat.mod_lt _ (by omega)
    have e : q ((q i).val+1) = q (i+1) := Fin.ext (Nat.mod_add_mod i k 1)
    unfold M
    rw [ite_eq_left h, e]
    by_cases a : i < k
    · have eq : (q i).val = i := Nat.mod_eq_of_lt a
      simp [witness,a,eq]
    · have eq : (q i).val = i-k :=
        (Nat.mod_eq_sub_mod (by omega : i ≥ k)).trans (Nat.mod_eq_of_lt (by omega))
      simp [witness,a,eq]
  · intro h
    exact ⟨⟨k,h⟩, false, ite_eq_right (by simp)⟩

private theorem separate {n k : ℕ} (M : Machine n) (s : ℕ → Fin n) (b : Bool)
    (runs : ∀ i, i < k → M (s i) b = some (act k b i, s (i+1))) :
    Function.Injective (fun i : Fin k => s i) := by
  have never : ∀ i j : ℕ, i < j → j < k → s i ≠ s j := by
    intro i j lt small eq
    have propagate : ∀ d, j+d < k → act k b (i+d) = act k b (j+d) ∧ s (i+d+1) = s (j+d+1) := by
      intro d
      induction d with
      | zero =>
        intro _
        have h := runs i (by omega)
        rw [eq, runs j small] at h
        exact (Prod.mk.inj (Option.some.inj h.symm))
      | succ d ih =>
        intro endd
        have same : s (i+(d+1)) = s (j+(d+1)) := (ih (by omega)).2
        have h := runs (i+(d+1)) (by omega)
        rw [same, runs (j+(d+1)) endd] at h
        exact (Prod.mk.inj (Option.some.inj h.symm))
    have bad := (propagate (k-1-j) (by omega)).1
    have e : i+(k-1-j)+1 < k := by omega
    have u : ¬ j+(k-1-j)+1 < k := by omega
    cases b <;> simp [act, e, u] at bad
  intro i j h
  rcases lt_trichotomy i.val j.val with l|l|l
  · exact False.elim (never _ _ l j.isLt h)
  · exact Fin.ext l
  · exact False.elim (never _ _ l i.isLt (Eq.symm h))

theorem sharp {n k : ℕ} {M : Machine n} {s : ℕ → Fin n}
    (fit : Fits M s (witness k) (2*k)) :
    k ≤ n ∧ (Hole M → k < n) := by
  have full : ∀ b : Bool, ∃ u : ℕ → Fin n,
      ∀ i, i < k → M (u i) b = some (act k b i, u (i+1)) := by
    intro b
    cases b with
    | false =>
      refine ⟨s,fun i h => ?_⟩
      simpa [witness,h] using fit i (by omega)
    | true =>
      refine ⟨fun i => s (k+i),fun i h => ?_⟩
      simpa [witness, Nat.add_assoc, show ¬ k+i < k by omega] using fit (k+i) (by omega)
  obtain ⟨u,r⟩ := full false
  have le := Fintype.card_le_of_injective _ (separate M u false r)
  simp only [Fintype.card_fin] at le
  refine ⟨le, ?_⟩
  rintro ⟨a,b,hole⟩
  by_contra notlt
  obtain ⟨v,g⟩ := full b
  have bij := (Fintype.bijective_iff_injective_and_card (fun i : Fin k => v i)).mpr
      ⟨separate M v b g, by simp only [Fintype.card_fin]; omega⟩
  obtain ⟨i,eq⟩ := bij.2 a
  change v i.val = a at eq
  have hit := g i.val i.isLt
  rw [eq,hole] at hit
  contradiction

def Can (n : ℕ) (w : Word) (len : ℕ) : Prop :=
  ∃ (M : Machine n) (s : ℕ → Fin n), Fits M s w len

def Reserved (n : ℕ) (w : Word) (len : ℕ) : Prop :=
  ∃ (M : Machine n) (s : ℕ → Fin n), Fits M s w len ∧ Hole M

/-- For each k ≥ 2 the earliest moving prefix on which a reserved halt
    can cost an extra state has length exactly 2k. The witness is binary,
    starts on blank tape and has the indicated minima for both conventions. -/
theorem earliest (k : ℕ) (hk : 2 ≤ k) :
    (∀ len, len < 2*k → ∀ w, Can k w len → Reserved k w len) ∧
    Blank (witness k) (2*k) ∧
    (∀ n, Can n (witness k) (2*k) ↔ k ≤ n) ∧
    (∀ n, Reserved n (witness k) (2*k) ↔ k < n) := by
  refine ⟨?_,physical hk,?_,?_⟩
  · rintro len lt w ⟨M,s,h⟩
    obtain ⟨N,g,u⟩ := shorter h lt
    exact ⟨N,s,g,u⟩
  · intro n
    constructor
    · rintro ⟨M,s,h⟩
      exact (sharp h).1
    · intro le
      obtain ⟨M,s,h,_⟩ := realize hk le
      exact ⟨M,s,h⟩
  · intro n
    constructor
    · rintro ⟨M,s,h,u⟩
      exact (sharp h).2 u
    · intro lt
      obtain ⟨M,s,h,u⟩ := realize hk (Nat.le_of_lt lt)
      exact ⟨M,s,h,u lt⟩

#print axioms earliest
#print axioms determined
#print axioms shorter
#print axioms physical
#print axioms realize
#print axioms sharp
end Sharp
