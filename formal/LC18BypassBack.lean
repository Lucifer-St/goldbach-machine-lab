import LC18BypassDrift

/- A reverse-invariant certificate for arbitrary sets of moves.
The same predecessor index may overapproximate many complete machines. -/
namespace LC18Bypass
open TMBridge

abbrev Slot := State × Bool
abbrev Index := Move → List Slot

def readSlot (M : Machine) (s : Slot) : Option Move :=
  if s.2 then (M s.1).2 else (M s.1).1

def Includes (I : Index) (M : Machine) : Prop :=
  ∀ s m, readSlot M s = some m → s ∈ I m

/-- Test the written symbol one cell behind the head. -/
def lastMove (x : Packed) (right : Bool) : Move :=
  ((if right then x.2.1 else x.2.2/2).testBit 0, right, x.1)

/-- Undo a step and reinstate the original symbol read in that slot. -/
def prior (x : Packed) (right : Bool) (s : Slot) : Packed :=
  if right then (s.1,x.2.1/2,Nat.bit s.2 x.2.2)
  else (s.1,Nat.bit (x.2.2.testBit 0) x.2.1,Nat.bit s.2 (x.2.2/2/2))

theorem putBack (n : ℕ) : Nat.bit (n.testBit 0) (n/2) = n := by
  apply Nat.eq_of_testBit_eq
  intro i
  cases i with
  | zero => exact Nat.testBit_bit_zero _ _
  | succ i => rw [Nat.testBit_succ,Nat.bit_div_two,Nat.testBit_div_two]

theorem reverseMove (x : Packed) (m : Move) :
    lastMove (go x m) m.2.1 = m ∧
    prior (go x m) m.2.1 (x.1,x.2.2.testBit 0) = x := by
  rcases x with ⟨s,l,r⟩
  rcases m with ⟨w,d,t⟩
  cases d <;> simp only [go,lastMove,prior,Bool.false_eq_true,↓reduceIte,Nat.bit_div_two,Nat.testBit_bit_zero,putBack] <;> simp

def allBack (I : Index) (C : List Packed) (x : Packed) (d : Bool) : Bool :=
  (I (lastMove x d)).all (fun s => C.contains (prior x d s))

def closed (I : Index) (C : List Packed) : Bool :=
  C.all (fun x => allBack I C x false && allBack I C x true)

def excludes (I : Index) (C : List Packed) (x y : Packed) : Bool :=
  !C.contains x && C.contains y && closed I C

variable {M : Machine} {I : Index} {C : List Packed} {x y : Packed} {n : ℕ}

theorem reverseClosed (bank : Includes I M) (check : closed I C = true)
    (st : packedStep M x = some y) (hy : y ∈ C) : x ∈ C := by
  rw [step_go] at st
  cases h : action M x with
  | none => rw [h] at st; contradiction
  | some m =>
    rw [h] at st
    have eq : go x m = y := Option.some.inj st
    subst y
    have hits := List.all_eq_true.mp check _ hy
    have both := Bool.and_eq_true_iff.mp hits
    have back : allBack I C (go x m) m.2.1 = true := by
      cases m.2.1
      · exact both.1
      · exact both.2
    have slot := bank (x.1,x.2.2.testBit 0) m h
    rw [allBack,(reverseMove x m).1] at back
    have yes := List.all_eq_true.mp back _ slot
    rw [(reverseMove x m).2] at yes
    simpa only [List.contains_iff_mem] using yes

theorem reversePrefix (bank : Includes I M) (check : closed I C = true)
    (steps : packedRun M x n = some y) (hy : y ∈ C) : x ∈ C := by
  induction n generalizing x with
  | zero =>
    have eq : x=y := Option.some.inj steps
    exact eq.symm ▸ hy
  | succ n ih =>
    rw [firstStep] at steps
    cases h : packedStep M x with
    | none => rw [h] at steps; contradiction
    | some z =>
      rw [h] at steps
      exact reverseClosed bank check h (ih steps)

theorem noTime (bank : Includes I M) (check : excludes I C x y = true)
    (n : ℕ) : run M (unpack x) n ≠ some (unpack y) := by
  intro tr
  simp only [excludes,Bool.and_eq_true,Bool.not_eq_true',List.contains_iff_mem] at check
  have mem := reversePrefix bank check.2 (complete tr) check.1.2
  have yes : C.contains x = true := List.contains_iff_mem.mpr mem
  rw [yes] at check
  exact Bool.noConfusion check.1.1

theorem rejectBack (g : Good M) (p q : ℕ) (hp : 2 ≤ p) (hq : 2 ≤ q)
    (bank : Includes I M) (C : List Packed)
    (check : excludes I C (word p q) (target p q) = true) : False := by
  obtain ⟨t,_,go⟩ := needed g p q hp hq
  exact noTime bank check t (sound go)

/- Move encoding for two independent arbitrary action slots.
0..71 denote 4·state + 2·right + bit. 72 denotes no transition. -/
abbrev Choice := Option Move

def tag : Choice → ℕ
  | none => 72
  | some (a,d,s) => 4*s.val + (if d then 2 else 0) + (if a then 1 else 0)

theorem bound (c : Choice) : tag c < 73 := by
  rcases c with _|⟨a,d,s⟩
  · decide
  · have := s.isLt
    cases a <;> cases d <;> simp only [tag,Bool.false_eq_true,↓reduceIte] <;> omega

theorem oneTag : Function.Injective tag := by
  rintro (_|⟨a,d,s⟩) (_|⟨b,r,t⟩) h
  · rfl
  · have := t.isLt
    cases b <;> cases r <;> simp [tag] at h <;> omega
  · have := s.isLt
    cases a <;> cases d <;> simp [tag] at h <;> omega
  · have eq : s = t := by
      apply Fin.ext
      simp only [tag] at h
      split_ifs at h <;> omega
    subst t
    cases a <;> cases d <;> cases b <;> cases r <;> first | rfl | simp only [tag,Bool.false_eq_true,↓reduceIte] at h; omega

theorem singleton {u v : Choice} (n : ℕ) (ev : tag v = n)
    (h : (2^n:ℕ).testBit (tag u) = true) : u = v := by
  rw [Nat.testBit_two_pow] at h
  exact oneTag ((of_decide_eq_true h).symm.trans ev.symm)

def allChoices := 2^73-1

abbrev Box := ℕ × ℕ

def out (u v : Choice) (b : Box) : Prop :=
  b.1.testBit (tag u) = true → b.2.testBit (tag v) = true → False

def avoids (u v : Choice) : List Box → Prop
  | [] => True
  | b::bs => out u v b ∧ avoids u v bs

def unionAt (i : ℕ) : List Box → ℕ
  | [] => 0
  | b::bs => (if b.1.testBit i then b.2 else 0) ||| unionAt i bs

def covers (bs : List Box) : Bool :=
  (List.range 73).all (fun i => unionAt i bs == allChoices)

theorem covered {u v : Choice} {bs : List Box} (h : avoids u v bs)
    (full : covers bs = true) : False := by
  have outside : (unionAt (tag u) bs).testBit (tag v) = false := by
    clear full
    induction bs with
    | nil => exact Nat.zero_testBit _
    | cons b bs ih =>
      rw [avoids] at h
      rw [unionAt,Nat.testBit_or,ih h.2,Bool.or_false]
      split
      · rename_i ht
        exact Bool.eq_false_iff.mpr (h.1 ht)
      · exact Nat.zero_testBit _
  have inside := List.all_eq_true.mp full _ (List.mem_range.mpr (bound u))
  rw [beq_iff_eq] at inside
  rw [inside,allChoices,Nat.testBit_two_pow_sub_one,decide_eq_true (bound v)] at outside
  contradiction

end LC18Bypass

