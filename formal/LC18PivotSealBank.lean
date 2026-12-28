import LC18PivotSealBase
namespace LC18PivotSeal
open TMBridge LC18Bypass

/-- Reverse incidence of the fixed moves. -/
def fixedIn (m : Move) : List Slot :=
  let w := m.1
  let r := m.2.1
  (![
  (if r then (if w then [(10,true)] else [(17,false)]) else (if w then [] else [])),
  (if r then (if w then [(4,false)] else []) else (if w then [] else [])),
  (if r then (if w then [] else [(11,true)]) else (if w then [(1,true)] else [])),
  (if r then (if w then [(3,true),(13,true)] else [(2,true)]) else (if w then [] else [])),
  (if r then (if w then [] else []) else (if w then [(12,true)] else [(3,false)])),
  (if r then (if w then [] else []) else (if w then [(4,true)] else [(5,true)])),
  (if r then (if w then [] else []) else (if w then [(6,true)] else [(5,false)])),
  (if r then (if w then [] else []) else (if w then [(6,false)] else [])),
  (if r then (if w then [(8,true),(17,true)] else [(7,false)]) else (if w then [] else [])),
  (if r then (if w then [(9,true)] else [(7,true)]) else (if w then [] else [])),
  (if r then (if w then [] else [(8,false)]) else (if w then [] else [])),
  (if r then (if w then [] else [(0,false)]) else (if w then [] else [])),
  (if r then (if w then [(12,false)] else [(9,false)]) else (if w then [] else [])),
  (if r then (if w then [(13,false)] else [(10,false)]) else (if w then [] else [])),
  (if r then (if w then [] else []) else (if w then [(14,true)] else [])),
  (if r then (if w then [(14,false)] else []) else (if w then [(15,true)] else [])),
  (if r then (if w then [] else [(0,true)]) else (if w then [(16,true)] else [])),
  (if r then (if w then [] else []) else (if w then [] else [(15,false)]))] : State → List Slot) m.2.2

def bank (A B C : ℕ) (m : Move) : List Slot :=
  fixedIn m ++ (if A.testBit (tag (some m)) then [(16,false)] else []) ++
    (if B.testBit (tag (some m)) then [(2,false)] else []) ++
    (if C.testBit (tag (some m)) then [(11,false)] else [])

private theorem fixedOK : ∀ i : State, ∀ b : Bool,
    (readSlot fixedRows (i,b)).all (fun m => (fixedIn m).contains (i,b)) = true := by decide

theorem includesBank {q c l : Choice} {A B C : ℕ}
    (Q : A.testBit (tag q) = true) (C0 : B.testBit (tag c) = true)
    (L : C.testBit (tag l) = true) : Includes (bank A B C) (pivot q c l) := by
  rintro ⟨i,b⟩ m hm
  by_cases h : i=16 ∧ b=false
  · obtain ⟨rfl,rfl⟩ := h
    change q = some m at hm
    rw [hm] at Q
    unfold bank
    rw [ite_eq_left Q]
    exact List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ (List.mem_cons_self ..)))
  by_cases j : i=2 ∧ b=false
  · obtain ⟨rfl,rfl⟩ := j
    change c = some m at hm
    rw [hm] at C0
    unfold bank
    rw [ite_eq_left C0]
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_self ..))
  by_cases k : i=11 ∧ b=false
  · obtain ⟨rfl,rfl⟩ := k
    change l = some m at hm
    rw [hm] at L
    unfold bank
    rw [ite_eq_left L]
    exact List.mem_append_right _ (List.mem_cons_self ..)
  have hh : readSlot fixedRows (i,b) = some m := by
    rw [← hm]
    unfold readSlot pivot
    cases b
    · have a : ¬ i=16 := fun z => h ⟨z,rfl⟩
      have x : ¬ i=2 := fun z => j ⟨z,rfl⟩
      have d : ¬ i=11 := fun z => k ⟨z,rfl⟩
      simp only [a,x,d,↓reduceIte]
    · simp only [↓reduceIte]; split_ifs <;> rfl
  have f := fixedOK i b
  rw [hh] at f
  exact List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.contains_iff_mem.mp f)))

theorem behind {q c l : Choice} (g : Good (pivot q c l))
    (p v A B C : ℕ) (D : List Packed) (hp : 2 ≤ p) (hv : 2 ≤ v)
    (h : excludes (bank A B C) D (word p v) (target p v) = true) :
    ban q c l A B C :=
  fun a b c => rejectBack g p v hp hv (includesBank a b c) D h

end LC18PivotSeal

