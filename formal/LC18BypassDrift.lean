import LC18BypassBase

/- A one-sided recurrence certificate in the exact infinite-tape
semantics. The prefix length changes by one after each move. -/
namespace LC18Bypass
open TMBridge

def Similar (d : Bool) (k : ℕ) (x y : Packed) : Prop :=
  x.1 = y.1 ∧
  (∀ i, d = false ∨ i < k → x.2.1.testBit i = y.2.1.testBit i) ∧
  (∀ i, d = true ∨ i ≤ k → x.2.2.testBit i = y.2.2.testBit i)

def checkTip (d : Bool) (k : ℕ) (x y : Packed) : Bool :=
  x.1 == y.1 &&
    (if d then x.2.1 % 2^k == y.2.1 % 2^k else x.2.1 == y.2.1) &&
    (if d then x.2.2 == y.2.2 else x.2.2 % 2^(k+1) == y.2.2 % 2^(k+1))

variable {d : Bool} {k t n i : ℕ} {x y z : Packed} {M : Machine}

theorem low_eq {a b : ℕ} (e : a % 2^k = b % 2^k) (hi : i < k) :
    a.testBit i = b.testBit i := by
  have h := congrArg (fun j => Nat.testBit j i) e
  simpa [Nat.testBit_mod_two_pow,hi] using h

theorem tip_ok (h : checkTip d k x y = true) : Similar d k x y := by
  cases d <;> simp only [checkTip, Bool.and_eq_true, beq_iff_eq,
    Bool.false_eq_true,↓reduceIte] at h
  · exact ⟨h.1.1,fun i _ => by rw [h.1.2],
      fun i b => low_eq h.2 (by rcases b with b|b; contradiction; omega)⟩
  · exact ⟨h.1.1,fun i b => low_eq h.1.2 (by rcases b with b|b; contradiction; exact b),
      fun i _ => by rw [h.2]⟩

def go (x : Packed) (v : Move) : Packed :=
  if v.2.1 then (v.2.2,Nat.bit v.1 x.2.1,x.2.2/2)
  else (v.2.2,x.2.1/2,Nat.bit (x.2.1.testBit 0) (Nat.bit v.1 (x.2.2/2)))

def action (T : Machine) (x : Packed) :=
  if x.2.2.testBit 0 then (T x.1).2 else (T x.1).1

theorem step_go (T : Machine) (c : Packed) :
    packedStep T c = (action T c).map (go c) := by
  rcases c with ⟨s,l,r⟩
  unfold packedStep action
  dsimp only
  cases (if r.testBit 0 then (T s).2 else (T s).1) with
  | none => rfl
  | some m => rcases m with ⟨b,r,s⟩; rfl

theorem same_action (h : Similar d k x y) (T : Machine) :
    action T x = action T y := by
  unfold action
  rw [h.1,h.2.2 _ (Or.inr (Nat.zero_le _))]

def width (d r : Bool) (k : ℕ) : ℕ := if d = r then k+1 else k-1

theorem move_similar (h : Similar d k x y) (v : Move)
    (ok : d = v.2.1 ∨ 0 < k) :
    Similar d (width d v.2.1 k) (go x v) (go y v) := by
  rcases v with ⟨b,r,s⟩
  have hl := h.2.1
  have hr := h.2.2
  cases r with
  | true =>
    refine ⟨rfl,?_,?_⟩
    · rintro (_|i) hi
      · exact (Nat.testBit_bit_zero b _).trans (Nat.testBit_bit_zero b _).symm
      · change (Nat.bit b _).testBit (i+1) = (Nat.bit b _).testBit (i+1)
        rw [Nat.testBit_succ,Nat.testBit_succ,Nat.bit_div_two,Nat.bit_div_two]
        apply hl
        cases d <;> simp [width] at hi ⊢; omega
    · intro i hi
      change (x.2.2/2).testBit i = (y.2.2/2).testBit i
      rw [Nat.testBit_div_two,Nat.testBit_div_two]
      apply hr
      cases d <;> simp [width] at hi ok ⊢; omega
  | false =>
    refine ⟨rfl,?_,?_⟩
    · intro i hi
      change (x.2.1/2).testBit i = (y.2.1/2).testBit i
      rw [Nat.testBit_div_two,Nat.testBit_div_two]
      apply hl
      cases d <;> simp [width] at hi ok ⊢; omega
    · intro i hi
      change (Nat.bit (x.2.1.testBit 0) (Nat.bit b (x.2.2/2))).testBit i =
        (Nat.bit (y.2.1.testBit 0) (Nat.bit b (y.2.2/2))).testBit i
      cases i with
      | zero =>
        rw [Nat.testBit_bit_zero,Nat.testBit_bit_zero]
        exact hl _ (by simpa using ok)
      | succ i =>
        rw [Nat.testBit_succ,Nat.testBit_succ,Nat.bit_div_two,Nat.bit_div_two]
        cases i with
        | zero => rw [Nat.testBit_bit_zero,Nat.testBit_bit_zero]
        | succ j =>
          rw [Nat.testBit_succ,Nat.testBit_succ,Nat.bit_div_two,Nat.bit_div_two,
              Nat.testBit_div_two,Nat.testBit_div_two]
          apply hr
          cases d <;> simp [width] at hi ⊢; omega

def segment (T : Machine) (d : Bool) : ℕ → ℕ → Packed → Option (ℕ × Packed)
  | 0,k,x => some (k,x)
  | n+1,k,x => (action T x).bind fun v =>
    if d = v.2.1 ∨ 0 < k then segment T d n (width d v.2.1 k) (go x v)
    else none

theorem shadow (h : segment M d n k x = some (t,y)) (e : Similar d k x z) :
    ∃ w, packedRun M z n = some w ∧ Similar d t y w := by
  induction n generalizing x k z with
  | zero =>
    rw [segment] at h
    have a := Option.some.inj h
    cases a
    exact ⟨z,rfl,e⟩
  | succ n ih =>
    rw [segment] at h
    rw [firstStep,step_go,← same_action e]
    cases a : action M x with
    | none => rw [a] at h; contradiction
    | some v =>
      rw [a,Option.bind_some] at h
      split at h
      · rename_i ok
        exact ih h (move_similar e v ok)
      · contradiction

/-- Once the visible part of both endpoints agrees and the final window
contains at least the initial one, indefinitely many further moves exist. -/
theorem escapes {w : Cfg} (before : run M w i = some (unpack x))
    (hn : 0 < n) (cert : segment M d n k x = some (t,y)) (enough : k ≤ t)
    (matchEnd : checkTip d k x y = true) :
    ∀ limit : ℕ, ∃ j c, limit ≤ j ∧ run M w j = some c := by
  have loop := tip_ok matchEnd
  have aux (m : ℕ) : ∃ j z, m ≤ j ∧ run M w j = some (unpack z) ∧ Similar d k x z := by
    induction m with
    | zero => exact ⟨i,x,by omega,before,rfl,fun _ _ => rfl,fun _ _ => rfl⟩
    | succ m ih =>
      obtain ⟨j,z,lt,run1,eq⟩ := ih
      obtain ⟨u,go,eu⟩ := shadow cert eq
      refine ⟨j+n,u,by omega,(LC18NoCycle.splice run1 n).trans (sound go),
        loop.1.trans eu.1,?_,?_⟩
      · intro r hr
        exact (loop.2.1 r hr).trans (eu.2.1 r (hr.imp_right (fun _ => by omega)))
      · intro r hr
        exact (loop.2.2 r hr).trans (eu.2.2 r (hr.imp_right (fun _ => by omega)))
  intro limit
  obtain ⟨j,z,hj,v,_⟩ := aux limit
  exact ⟨j,_,hj,v⟩

theorem rejectRay (g : Good M) (p q i n : ℕ) (d : Bool) (k t : ℕ) (x y : Packed)
    (before : packedRun M (word p q) i = some x)
    (cert : segment M d n k x = some (t,y))
    (matchEnd : checkTip d k x y = true)
    (bounds : 0 < n ∧ k ≤ t)
    (ends : leads 11 24 p q = true) : False := by
  obtain ⟨h,_,last⟩ := terminal g p q 11 24 ends
  obtain ⟨j,_,lt,hit⟩ := escapes (start before) bounds.1 cert bounds.2 matchEnd (h+1)
  have := (tailRun last (g.stop _) hit).1
  omega

end LC18Bypass

