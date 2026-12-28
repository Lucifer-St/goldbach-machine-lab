import Mathlib.Computability.TuringMachine.Tape
import Mathlib.Data.Nat.Prime.Defs

/-
Modified in Goldbach Machine Lab. The divisor-test source is Cryptids
CatalanMersenne16.lean at 3666b3b8ccf577211355de4c61d7647ec47bd363.
The e525a72 revision below covers the other four files.
-/

/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under the Apache License, Version 2.0, included in the repository LICENSE.

The trimmed-tape semantics and the integer-coordinate interpretation are adapted
from TmGoldbach19PrimePairStep and Teruhashisama's formalization with Gemini-neon
assistance in Google DeepMind's Cryptids (Goldbach19.lean, Machines.lean,
ErdosTernary14.lean, and Goldbach21.lean), revision e525a72eafd243c034206e4a1ac2220f63661518.

The downward divisor test is adapted from the Google DeepMind Cryptids
CatalanMersenne16.lean proof and the catalan_mersenne_16 machine of we* (@mizopl).
Here it is reflected, works between arbitrary outer tapes, shares its entrance
with a stop test, and records a selectable bit on exit.
https://github.com/google-deepmind/cryptids
-/

namespace TMKernel

open Turing (Dir)

/-- Predicate that a `List Γ` has no trailing blank (`default`) symbol. -/
def ListBlank.IsTrimmed {Γ : Type*} [Inhabited Γ] : List Γ → Prop
  | [] => True
  | [a] => a ≠ default
  | _ :: b :: xs => ListBlank.IsTrimmed (b :: xs)

/-- Prepend `a` onto a blank-trimmed `List Γ`, dropping `a` iff `a = default` on `[]`. -/
def ListBlank.trimCons {Γ : Type*} [Inhabited Γ] [DecidableEq Γ] (a : Γ) : List Γ → List Γ
  | [] => if a = default then [] else [a]
  | b :: xs => a :: b :: xs

/-- Half-tape of a Turing machine, represented concretely as a `List Γ` in canonical blank-trimmed
normal form (no trailing `default` symbols) so `ListBlank`, `Tape`, and `Halts` require zero
axioms (`Quot`, `Quot.sound`, `propext`, and `Classical.choice` are all avoided). -/
structure ListBlank (Γ : Type*) [Inhabited Γ] where
  ofTrimmed ::
  toList : List Γ
  isTrimmed : ListBlank.IsTrimmed toList

instance ListBlank.inhabited {Γ : Type*} [Inhabited Γ] : Inhabited (ListBlank Γ) :=
  ⟨⟨[], trivial⟩⟩

/-- Head symbol of a `ListBlank`. -/
def ListBlank.head {Γ : Type*} [Inhabited Γ] (l : ListBlank Γ) : Γ :=
  l.toList.headI

theorem ListBlank.isTrimmed_tail {Γ : Type*} [Inhabited Γ] {l : List Γ} :
    ListBlank.IsTrimmed l → ListBlank.IsTrimmed l.tail :=
  List.casesOn (motive := fun xs => ListBlank.IsTrimmed xs → ListBlank.IsTrimmed xs.tail) l
    (fun _ => trivial)
    (fun a tl =>
      List.casesOn (motive := fun ys => ListBlank.IsTrimmed (a :: ys) → ListBlank.IsTrimmed ys) tl
        (fun _ => trivial)
        (fun _ _ h => h))

/-- Tail of a `ListBlank`. -/
def ListBlank.tail {Γ : Type*} [Inhabited Γ] (l : ListBlank Γ) : ListBlank Γ :=
  ⟨l.toList.tail, ListBlank.isTrimmed_tail l.isTrimmed⟩

theorem ListBlank.isTrimmed_trimCons {Γ : Type*} [Inhabited Γ] [DecidableEq Γ] (a : Γ)
    {l : List Γ} : ListBlank.IsTrimmed l → ListBlank.IsTrimmed (ListBlank.trimCons a l) :=
  List.casesOn (motive := fun xs =>
      ListBlank.IsTrimmed xs → ListBlank.IsTrimmed (ListBlank.trimCons a xs)) l
    (fun _ => by
      change ListBlank.IsTrimmed (if a = default then [] else [a])
      by_cases h : a = default
      · rw [ite_eq_left h]; exact trivial
      · rw [ite_eq_right h]; exact h)
    (fun b tl =>
      List.casesOn (motive := fun ys =>
          ListBlank.IsTrimmed (b :: ys) → ListBlank.IsTrimmed (a :: b :: ys)) tl
        (fun h => h)
        (fun _ _ h => h))

/-- Prepend a symbol onto a `ListBlank`. -/
def ListBlank.cons {Γ : Type*} [Inhabited Γ] [DecidableEq Γ] (a : Γ) (l : ListBlank Γ) :
    ListBlank Γ :=
  ⟨ListBlank.trimCons a l.toList, ListBlank.isTrimmed_trimCons a l.isTrimmed⟩

/-- Prepend a finite `List` of symbols onto a `ListBlank`. -/
@[simp]
def ListBlank.append {Γ : Type*} [Inhabited Γ] [DecidableEq Γ] :
    List Γ → ListBlank Γ → ListBlank Γ
  | [], L => L
  | a :: l, L => ListBlank.cons a (ListBlank.append l L)

/-- Canonical map turning a `List Γ` into a `ListBlank Γ` by trimming trailing blanks. -/
def ListBlank.mk {Γ : Type*} [Inhabited Γ] [DecidableEq Γ] (l : List Γ) : ListBlank Γ :=
  ListBlank.append l default

/-- Bidirectional Turing machine tape over alphabet `Γ`. -/
structure Tape (Γ : Type*) [Inhabited Γ] where
  head : Γ
  left : ListBlank Γ
  right : ListBlank Γ

instance Tape.inhabited {Γ : Type*} [Inhabited Γ] : Inhabited (Tape Γ) :=
  ⟨⟨default, default, default⟩⟩

/-- Shift the tape in response to a head movement `Dir.left` or `Dir.right`. -/
def Tape.move {Γ : Type*} [Inhabited Γ] [DecidableEq Γ] : Dir → Tape Γ → Tape Γ
  | Dir.left, ⟨a, L, R⟩ => ⟨L.head, L.tail, R.cons a⟩
  | Dir.right, ⟨a, L, R⟩ => ⟨R.head, L.cons a, R.tail⟩

/-- Replace the symbol under the head. -/
def Tape.write {Γ : Type*} [Inhabited Γ] (b : Γ) (T : Tape Γ) : Tape Γ :=
  { T with head := b }

/-- Construct a tape from a left half-tape and an inclusive right half-tape. -/
def Tape.mk' {Γ : Type*} [Inhabited Γ] (L R : ListBlank Γ) : Tape Γ :=
  ⟨R.head, L, R.tail⟩

/-- A transition table: for a state and the symbol under the head, either the
symbol to write, the direction to move and the state to enter, or `none` to
halt. -/
structure Machine (states symbols : ℕ) where
  transition : Fin states → Fin symbols → Option (Fin symbols × Dir × Fin states)

variable {states symbols : ℕ} [NeZero states] [NeZero symbols]

/-- A configuration: the current state and the tape, whose `head` is the
symbol under the head. -/
structure Cfg (states symbols : ℕ) [NeZero symbols] where
  state : Fin states
  tape : Tape (Fin symbols)

/-- One step, or `none` when the transition is missing. -/
def step (M : Machine states symbols) : Cfg states symbols → Option (Cfg states symbols)
  | ⟨q, T⟩ => (M.transition q T.head).map fun ⟨a, d, q'⟩ => ⟨q', (T.write a).move d⟩

theorem ListBlank.ext {Γ : Type*} [Inhabited Γ] {l₁ l₂ : ListBlank Γ}
    (h : l₁.toList = l₂.toList) : l₁ = l₂ := by
  cases l₁; cases l₂; cases h; rfl

@[simp]
theorem ListBlank.cons_default_default {Γ : Type*} [Inhabited Γ] [DecidableEq Γ] :
    (default : ListBlank Γ).cons default = default := by
  apply ListBlank.ext
  exact ite_eq_left rfl

@[simp]
theorem ListBlank.head_cons {Γ : Type*} [Inhabited Γ] [DecidableEq Γ] (a : Γ)
    (l : ListBlank Γ) : (l.cons a).head = a := by
  rcases l with ⟨_ | ⟨b, xs⟩, _⟩
  · change (if a = default then [] else [a]).headI = a
    by_cases h : a = default
    · rw [ite_eq_left h]; exact h.symm
    · rw [ite_eq_right h]; rfl
  · rfl

@[simp]
theorem ListBlank.tail_cons {Γ : Type*} [Inhabited Γ] [DecidableEq Γ] (a : Γ)
    (l : ListBlank Γ) : (l.cons a).tail = l := by
  apply ListBlank.ext
  rcases l with ⟨_ | ⟨b, xs⟩, _⟩
  · change (if a = default then [] else [a]).tail = []
    by_cases h : a = default
    · rw [ite_eq_left h]; rfl
    · rw [ite_eq_right h]; rfl
  · rfl

@[simp]
theorem ListBlank.cons_head_tail {Γ : Type*} [Inhabited Γ] [DecidableEq Γ]
    (l : ListBlank Γ) : l.tail.cons l.head = l := by
  apply ListBlank.ext
  rcases l with ⟨_ | ⟨a, _ | ⟨b, xs⟩⟩, h⟩
  · exact ite_eq_left rfl
  · exact ite_eq_right h
  · rfl

@[simp]
theorem ListBlank.cons_mk {Γ : Type*} [Inhabited Γ] [DecidableEq Γ] (a : Γ) (l : List Γ) :
    ListBlank.cons a (ListBlank.mk l) = ListBlank.mk (a :: l) :=
  rfl

@[simp]
theorem ListBlank.head_mk {Γ : Type*} [Inhabited Γ] [DecidableEq Γ] (l : List Γ) :
    ListBlank.head (ListBlank.mk l) = l.headI := by
  cases l with
  | nil => rfl
  | cons a xs => exact ListBlank.head_cons a (ListBlank.mk xs)

@[simp]
theorem ListBlank.tail_mk {Γ : Type*} [Inhabited Γ] [DecidableEq Γ] (l : List Γ) :
    ListBlank.tail (ListBlank.mk l) = ListBlank.mk l.tail := by
  cases l with
  | nil => rfl
  | cons a xs => exact ListBlank.tail_cons a (ListBlank.mk xs)

@[simp]
theorem Tape.write_self {Γ : Type*} [Inhabited Γ] : ∀ T : Tape Γ, T.write T.1 = T
  | ⟨_, _, _⟩ => rfl

@[simp]
theorem Tape.write_mk {Γ : Type*} [Inhabited Γ] (a b : Γ) (L R : ListBlank Γ) :
    (Tape.mk a L R).write b = Tape.mk b L R :=
  rfl

@[simp]
theorem Tape.mk'_left {Γ : Type*} [Inhabited Γ] (L R : ListBlank Γ) : (Tape.mk' L R).left = L :=
  rfl

@[simp]
theorem Tape.mk'_head {Γ : Type*} [Inhabited Γ] (L R : ListBlank Γ) :
    (Tape.mk' L R).head = R.head :=
  rfl

@[simp]
theorem Tape.mk'_right {Γ : Type*} [Inhabited Γ] (L R : ListBlank Γ) :
    (Tape.mk' L R).right = R.tail :=
  rfl

/-- The `n`-th symbol of a `ListBlank`. -/
def ListBlank.nth {Γ : Type*} [Inhabited Γ] : ListBlank Γ → ℕ → Γ
  | l, 0 => l.head
  | l, n + 1 => l.tail.nth n

@[simp]
theorem ListBlank.nth_zero {Γ : Type*} [Inhabited Γ] (l : ListBlank Γ) : l.nth 0 = l.head :=
  rfl

@[simp]
theorem ListBlank.nth_succ {Γ : Type*} [Inhabited Γ] (l : ListBlank Γ) (n : ℕ) :
    l.nth (n + 1) = l.tail.nth n :=
  rfl

theorem ListBlank.append_assoc {Γ : Type*} [Inhabited Γ] [DecidableEq Γ]
    (l₁ l₂ : List Γ) (l₃ : ListBlank Γ) :
    ListBlank.append (l₁ ++ l₂) l₃ = ListBlank.append l₁ (ListBlank.append l₂ l₃) := by
  induction l₁ with
  | nil => rfl
  | cons a xs ih => exact congrArg (ListBlank.cons a) ih

abbrev FlatMove (k : ℕ) := Bool × Bool × Fin k
abbrev FlatMachine (k : ℕ) := Fin k → Option (FlatMove k) × Option (FlatMove k)
abbrev FlatCfg (k : ℕ) := Fin k × (ℤ → Bool)

def readBit (a : Fin 2) : Bool := decide (a = 1)
def symbol (b : Bool) : Fin 2 := if b then 1 else 0
def direction (r : Bool) : Dir := if r then .right else .left
def shift (r : Bool) : ℤ := if r then 1 else -1

def flatAction (table : FlatMachine 18) (q : Fin 18) (b : Bool) : Option (FlatMove 18) :=
  if b then (table q).2 else (table q).1

def liftMove : FlatMove 18 → Fin 2 × Dir × Fin 18
  | (b,r,q) => (symbol b, direction r, q)

def liftMachine (table : FlatMachine 18) : Machine 18 2 := ⟨fun q a => (flatAction table q (readBit a)).map liftMove⟩

def flatWrite (t : ℤ → Bool) : FlatMove 18 → FlatCfg 18
  | (b,r,q) => (q, fun i => let j := i + shift r; if j = 0 then b else t j)

def flatStep (table : FlatMachine 18) (c : FlatCfg 18) : Option (FlatCfg 18) :=
  (flatAction table c.1 (c.2 0)).map (flatWrite c.2)

def iter {α : Type} (f : α → Option α) (c : α) (n : ℕ) : Option α :=
  Nat.rec (motive := fun _ => Option α) (some c) (fun _ prev => prev.bind f) n

def nSteps {Q : ℕ} [NeZero Q] (m : Machine Q 2) (n : ℕ) (c : Cfg Q 2) : Option (Cfg Q 2) :=
  iter (step m) c n

theorem step_one {Q : ℕ} [NeZero Q] {m : Machine Q 2} {a b : Cfg Q 2}
    (h : step m a = some b) : nSteps m 1 a = some b := h

theorem nSteps_bind_eq {Q : ℕ} [NeZero Q] {M : Machine Q 2} {m n : ℕ} {a b c : Cfg Q 2}
    (h : nSteps M m a = some b) (h' : nSteps M n b = some c) : nSteps M (m+n) a = some c := by
  have hs : ∀ r, nSteps M (m+r) a = nSteps M r b := by
    intro r
    induction r with
    | zero => exact h
    | succ r ih =>
      change (nSteps M (m+r) a).bind (step M) = (nSteps M r b).bind (step M)
      rw [ih]
  exact (hs n).trans h'

def B0 : ListBlank (Fin 2) := ListBlank.mk []
theorem B0_cons_zero : B0.cons 0 = B0 := rfl
@[simp] theorem blank_head : (ListBlank.mk ([] : List (Fin 2))).head = 0 := rfl
@[simp] theorem blank_tail : (ListBlank.mk ([] : List (Fin 2))).tail = ListBlank.mk ([] : List (Fin 2)) := rfl
def leftTape (L R : ListBlank (Fin 2)) : Tape (Fin 2) := ⟨L.head,L.tail,R⟩

/-- `k` ones followed by `L`. -/
def ones (k : ℕ) (L : ListBlank (Fin 2)) : ListBlank (Fin 2) :=
  ListBlank.append (List.replicate k 1) L

theorem ones_succ' (k : ℕ) (L : ListBlank (Fin 2)) : ones (k + 1) L = ones k (L.cons 1) := by
  rw [ones, List.replicate_succ', ListBlank.append_assoc]
  rfl

theorem ones_add (j k : ℕ) (L : ListBlank (Fin 2)) : ones (j + k) L = ones j (ones k L) := by
  rw [ones, List.replicate_add, ListBlank.append_assoc]
  rfl

/-! ### Tape Helpers & Positive-Step Reachability -/

def zeros : ℕ → ListBlank (Fin 2) → ListBlank (Fin 2)
  | 0, X => X
  | k + 1, X => (zeros k X).cons 0

theorem zeros_zero (X : ListBlank (Fin 2)) : zeros 0 X = X := rfl

theorem zeros_succ (k : ℕ) (X : ListBlank (Fin 2)) :
    zeros (k + 1) X = (zeros k X).cons 0 := rfl

theorem zeros_add (a b : ℕ) (X : ListBlank (Fin 2)) :
    zeros (a + b) X = zeros a (zeros b X) := by
  induction a with
  | zero => simp [zeros_zero]
  | succ a ih => rw [Nat.succ_add, zeros_succ, zeros_succ, ih]

theorem zeros_succ_right (k : ℕ) (X : ListBlank (Fin 2)) :
    zeros (k + 1) X = zeros k (X.cons 0) := by
  rw [zeros_add]; rfl

theorem ones_zero (X : ListBlank (Fin 2)) : ones 0 X = X := rfl

theorem ones_succ (k : ℕ) (X : ListBlank (Fin 2)) :
    ones (k + 1) X = (ones k X).cons 1 := rfl

theorem mk'_cons (L R : ListBlank (Fin 2)) (a : Fin 2) :
    Tape.mk' L (R.cons a) = ⟨a, L, R⟩ := by
  simp only [Tape.mk', ListBlank.head_cons, ListBlank.tail_cons]

theorem mkL_cons (L R : ListBlank (Fin 2)) (a : Fin 2) :
    leftTape (L.cons a) R = ⟨a, L, R⟩ := by
  simp only [leftTape, ListBlank.head_cons, ListBlank.tail_cons]

variable {M : Machine 18 2}

theorem stepR {q q' : Fin 18} {a b : Fin 2}
    (h : M.transition q a = some (b, .right, q'))
    (L R : ListBlank (Fin 2)) :
    step M ⟨q, ⟨a, L, R⟩⟩ = some ⟨q', Tape.mk' (L.cons b) R⟩ := by
  simp only [step, h, Option.map_some]; rfl

theorem stepL {q q' : Fin 18} {a b : Fin 2}
    (h : M.transition q a = some (b, .left, q'))
    (L R : ListBlank (Fin 2)) :
    step M ⟨q, ⟨a, L, R⟩⟩ = some ⟨q', leftTape L (R.cons b)⟩ := by
  simp only [step, h, Option.map_some]; rfl

def Reach (M : Machine 18 2) (c₁ c₂ : Cfg 18 2) : Prop :=
  ∃ s : ℕ, nSteps M s c₁ = some c₂

def ReachPos (M : Machine 18 2) (c₁ c₂ : Cfg 18 2) : Prop :=
  ∃ s : ℕ, 1 ≤ s ∧ nSteps M s c₁ = some c₂

theorem reach_refl (c : Cfg 18 2) : Reach M c c := ⟨0, rfl⟩

theorem reach_one {c₁ c₂ : Cfg 18 2} (h : step M c₁ = some c₂) :
    Reach M c₁ c₂ :=
  ⟨1, step_one h⟩

theorem reachPos_one {c₁ c₂ : Cfg 18 2} (h : step M c₁ = some c₂) :
    ReachPos M c₁ c₂ :=
  ⟨1, le_rfl, step_one h⟩

theorem reach_trans {c₁ c₂ c₃ : Cfg 18 2} (h₁ : Reach M c₁ c₂) (h₂ : Reach M c₂ c₃) :
    Reach M c₁ c₃ := by
  obtain ⟨s₁, hs₁⟩ := h₁
  obtain ⟨s₂, hs₂⟩ := h₂
  exact ⟨s₁ + s₂, nSteps_bind_eq hs₁ hs₂⟩

theorem reachPos_trans {c₁ c₂ c₃ : Cfg 18 2} (h₁ : ReachPos M c₁ c₂) (h₂ : ReachPos M c₂ c₃) :
    ReachPos M c₁ c₃ := by
  obtain ⟨s₁, hs₁p, hs₁⟩ := h₁
  obtain ⟨s₂, _, hs₂⟩ := h₂
  exact ⟨s₁ + s₂, by omega, nSteps_bind_eq hs₁ hs₂⟩

theorem reachPos_trans_reach {c₁ c₂ c₃ : Cfg 18 2}
    (h₁ : ReachPos M c₁ c₂) (h₂ : Reach M c₂ c₃) : ReachPos M c₁ c₃ := by
  obtain ⟨s₁, hs₁p, hs₁⟩ := h₁
  obtain ⟨s₂, hs₂⟩ := h₂
  exact ⟨s₁ + s₂, by omega, nSteps_bind_eq hs₁ hs₂⟩

theorem reachPos_to_reach {c₁ c₂ : Cfg 18 2} (h : ReachPos M c₁ c₂) : Reach M c₁ c₂ := by
  obtain ⟨s, _, hs⟩ := h
  exact ⟨s, hs⟩

/-! Interpretation of the two half-tapes in the integer-coordinate semantics. -/

def look (t : Tape (Fin 2)) : ℤ → Fin 2
  | .ofNat 0 => t.head
  | .ofNat (n+1) => t.right.nth n
  | .negSucc n => t.left.nth n

theorem look_left (t : Tape (Fin 2)) (i : ℤ) :
    look (t.move .left) i = look t (i + (-1)) := by
  cases t with
  | mk a l r =>
    cases i with
    | negSucc n =>
      rw [show Int.negSucc n + (-1) = Int.negSucc (n+1) by omega] <;> rfl
    | ofNat n =>
      cases n with
      | zero => rfl
      | succ n =>
        rw [show Int.ofNat (n+1) + (-1) = Int.ofNat n by
          change ((n+1 : ℕ) : ℤ) + (-1) = (n : ℤ)
          omega]
        cases n with
        | zero => exact ListBlank.head_cons _ _
        | succ k =>
          change ((r.cons a).tail).nth k = r.nth k
          rw [ListBlank.tail_cons]

theorem look_right (t : Tape (Fin 2)) (i : ℤ) :
    look (t.move .right) i = look t (i + 1) := by
  cases t with
  | mk a l r =>
    cases i with
    | ofNat n =>
      rw [show Int.ofNat n + 1 = Int.ofNat (n+1) by
        change (n : ℤ) + 1 = ((n+1 : ℕ) : ℤ)
        omega]
      cases n <;> rfl
    | negSucc n =>
      cases n with
      | zero => exact ListBlank.head_cons _ _
      | succ k =>
        rw [show Int.negSucc (k+1) + 1 = Int.negSucc k by omega]
        change ((l.cons a).tail).nth k = l.nth k
        rw [ListBlank.tail_cons]

theorem look_move (t : Tape (Fin 2)) (r : Bool) (i : ℤ) :
    look (t.move (direction r)) i = look t (i+shift r) := by
  cases r
  · exact look_left t i
  · exact look_right t i

theorem look_write (t : Tape (Fin 2)) (b : Fin 2) (i : ℤ) :
    look (t.write b) i = if i = 0 then b else look t i := by
  cases i with
  | ofNat n => cases n <;> rfl
  | negSucc n => rfl

theorem bit_symbol (b : Bool) : readBit (symbol b) = b := by cases b <;> decide
theorem bit_zero : readBit 0 = false := by decide
theorem bit_one : readBit 1 = true := by decide

def toFlat (c : Cfg 18 2) : FlatCfg 18 :=
  (c.state, fun i => readBit (look c.tape i))

theorem step_toFlat (table : FlatMachine 18) (c : Cfg 18 2) :
    (step (liftMachine table) c).map toFlat = flatStep table (toFlat c) := by
  rcases c with ⟨q,t⟩
  change (((flatAction table q (readBit t.head)).map liftMove).map
      (fun (a,d,q') => (⟨q', (t.write a).move d⟩ : Cfg 18 2))).map toFlat =
    (flatAction table q (readBit t.head)).map (flatWrite (fun i => readBit (look t i)))
  cases h : flatAction table q (readBit t.head) with
  | none => rfl
  | some mv =>
    rcases mv with ⟨b,r,q'⟩
    change some (toFlat ⟨q', (t.write (symbol b)).move (direction r)⟩) =
      some (q', fun i => if i+shift r = 0 then b else readBit (look t (i+shift r)))
    apply congrArg some
    apply Prod.ext
    · rfl
    · funext i
      change readBit (look ((t.write (symbol b)).move (direction r)) i) = _
      rw [look_move, look_write]
      by_cases hz : i+shift r = 0 <;> simp [hz, bit_symbol]

theorem run_toFlat (table : FlatMachine 18) (c : Cfg 18 2) (n : ℕ) :
    (nSteps (liftMachine table) n c).map toFlat = iter (flatStep table) (toFlat c) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change ((nSteps (liftMachine table) n c).bind (step (liftMachine table))).map toFlat =
      (iter (flatStep table) (toFlat c) n).bind (flatStep table)
    rw [← ih]
    cases h : nSteps (liftMachine table) n c with
    | none => rfl
    | some s => exact step_toFlat table s

theorem nth_blank (n : ℕ) : B0.nth n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

theorem nth_ones (k n : ℕ) (l : ListBlank (Fin 2)) :
    (ones k l).nth n = if n < k then 1 else l.nth (n-k) := by
  induction k generalizing n with
  | zero => simp [ones_zero]
  | succ k ih =>
    rw [ones_succ]
    cases n with
    | zero => simp
    | succ n =>
      simpa only [ListBlank.nth_succ, ListBlank.tail_cons, Nat.succ_lt_succ_iff,
        Nat.succ_sub_succ_eq_sub] using ih n

theorem pair_right (p q n : ℕ) :
    readBit ((ones p ((ones (q+1) B0).cons 0)).nth n) =
      decide (n < p ∨ (p < n ∧ n ≤ p+q+1)) := by
  rw [nth_ones]
  by_cases hp : n < p
  · simp [hp, bit_one]
  · rw [ite_eq_right hp]
    by_cases he : n = p
    · subst n
      simp [bit_zero]
    · let r := n - (p+1)
      have hr : n-p = r+1 := by dsimp [r]; omega
      rw [hr, ListBlank.nth_succ, ListBlank.tail_cons, nth_ones]
      by_cases hq : r < q+1
      · have hc : n < p ∨ (p<n ∧ n ≤ p+q+1) := by omega
        simp [hq,hc,bit_one]
      · have hc : ¬ (n < p ∨ (p<n ∧ n ≤ p+q+1)) := by omega
        simp [hq,hc,nth_blank,bit_zero]

def pairCfg (entry : Fin 18) (p q : ℕ) : Cfg 18 2 :=
  ⟨entry, ⟨1, B0, ones p ((ones (q+1) B0).cons 0)⟩⟩

def flatPair (entry : Fin 18) (p q : ℕ) : FlatCfg 18 := (entry,fun i : ℤ =>
  decide ((0 ≤ i ∧ i ≤ (p : ℤ)) ∨ ((p : ℤ)+2 ≤ i ∧ i ≤ (p : ℤ)+(q : ℤ)+2)))

theorem view_pair (entry : Fin 18) (p q : ℕ) : toFlat (pairCfg entry p q) = flatPair entry p q := by
  apply Prod.ext
  · rfl
  · funext i
    cases i with
    | negSucc n =>
      change readBit (B0.nth n) = decide _
      rw [nth_blank, bit_zero]
      symm
      apply decide_eq_false
      omega
    | ofNat n =>
      cases n with
      | zero =>
        change readBit 1 = decide ((0 ≤ (0 : ℤ) ∧ (0 : ℤ) ≤ p) ∨ ((p : ℤ)+2 ≤ 0 ∧ 0 ≤ (p : ℤ)+q+2))
        simp [bit_one]
      | succ n =>
        change readBit ((ones p ((ones (q+1) B0).cons 0)).nth n) = decide _
        rw [pair_right]
        apply decide_eq_decide.mpr
        rw [show Int.ofNat (n+1) = (n : ℤ) + 1 by
          change ((n+1 : ℕ) : ℤ) = _
          omega]
        omega


def flatReaches (table : FlatMachine 18) (entry : Fin 18) (p q a b : ℕ) : Prop :=
  ∃ t : ℕ, 0 < t ∧ iter (flatStep table) (flatPair entry p q) t = some (flatPair entry a b)

theorem transfer_pair {table : FlatMachine 18} {entry : Fin 18} {p q a b : ℕ}
    (h : ReachPos (liftMachine table) (pairCfg entry p q) (pairCfg entry a b)) :
    flatReaches table entry p q a b := by
  obtain ⟨t,ht,hr⟩ := h
  refine ⟨t,by omega,?_⟩
  have hf := run_toFlat table (pairCfg entry p q) t
  rw [hr, Option.map_some, view_pair, view_pair] at hf
  exact hf.symm

/-- The downward divisor test uses no assumptions about the K transitions,
the stop action N0, or any of the outer-controller rows. -/
structure Kernel (M : Machine 18 2) (bit : Fin 2) : Prop where
  a0 : M.transition 0 0 = some (0, .left, 1)
  a1 : M.transition 0 1 = some (1, .right, 13)
  b0 : M.transition 1 0 = some (1, .left, 1)
  b1 : M.transition 1 1 = some (0, .left, 2)
  c0 : M.transition 2 0 = some (1, .left, 3)
  c1 : M.transition 2 1 = some (1, .left, 2)
  d0 : M.transition 3 0 = some (0, .right, 7)
  d1 : M.transition 3 1 = some (0, .right, 4)
  e0 : M.transition 4 0 = some (1, .right, 5)
  e1 : M.transition 4 1 = some (1, .right, 4)
  f0 : M.transition 5 0 = some (1, .left, 0)
  f1 : M.transition 5 1 = some (0, .right, 5)
  g0 : M.transition 6 0 = some (0, .left, 0)
  g1 : M.transition 6 1 = some (0, .right, 6)
  h0 : M.transition 7 0 = some (0, .right, 8)
  h1 : M.transition 7 1 = some (1, .right, 7)
  i0 : M.transition 8 0 = some (bit, .right, 10)
  i1 : M.transition 8 1 = some (1, .right, 9)
  j0 : M.transition 9 0 = some (0, .right, 6)
  j1 : M.transition 9 1 = some (0, .right, 9)
  n1 : M.transition 13 1 = some (0, .right, 6)

abbrev Half := ListBlank (Fin 2)

def entryCfg (L R : Half) (p : ℕ) : Cfg 18 2 :=
  ⟨0, ⟨1, (L.cons 0).cons 0, ones (p - 1) (R.cons 0)⟩⟩

def primeExitCfg (bit : Fin 2) (L R : Half) (s : ℕ) : Cfg 18 2 :=
  ⟨10, ⟨0, ((ones s (L.cons 0)).cons 0).cons bit, R⟩⟩

def compExitCfg (bit : Fin 2) (L R : Half) (e s : ℕ) : Cfg 18 2 :=
  ⟨10, ⟨1, ((ones s (L.cons 0)).cons 0).cons bit, ones e (R.cons 0)⟩⟩

/-! ### Scans between symbols on the two half-tapes -/

theorem scanL01 {q : Fin 18} (h : M.transition q 0 = some (1, .left, q))
    (k : ℕ) (L R : Half) :
    Reach M ⟨q, leftTape (zeros k L) R⟩ ⟨q, leftTape L (ones k R)⟩ := by
  induction k generalizing R with
  | zero => exact reach_refl _
  | succ k ih =>
    rw [zeros_succ, mkL_cons, ones_succ']
    exact reach_trans (reach_one (stepL h _ _)) (ih (R.cons 1))

theorem scanL11 {q : Fin 18} (h : M.transition q 1 = some (1, .left, q))
    (k : ℕ) (L R : Half) :
    Reach M ⟨q, leftTape (ones k L) R⟩ ⟨q, leftTape L (ones k R)⟩ := by
  induction k generalizing R with
  | zero => exact reach_refl _
  | succ k ih =>
    rw [ones_succ, mkL_cons, ones_succ']
    exact reach_trans (reach_one (stepL h _ _)) (ih (R.cons 1))

theorem scanR10 {q : Fin 18} (h : M.transition q 1 = some (0, .right, q))
    (k : ℕ) (L R : Half) :
    Reach M ⟨q, Tape.mk' L (ones k R)⟩ ⟨q, Tape.mk' (zeros k L) R⟩ := by
  induction k generalizing L with
  | zero => exact reach_refl _
  | succ k ih =>
    rw [ones_succ, mk'_cons, zeros_succ_right]
    exact reach_trans (reach_one (stepR h _ _)) (ih (L.cons 0))

theorem scanR11 {q : Fin 18} (h : M.transition q 1 = some (1, .right, q))
    (k : ℕ) (L R : Half) :
    Reach M ⟨q, Tape.mk' L (ones k R)⟩ ⟨q, Tape.mk' (ones k L) R⟩ := by
  induction k generalizing L with
  | zero => exact reach_refl _
  | succ k ih =>
    rw [ones_succ, mk'_cons, ones_succ']
    exact reach_trans (reach_one (stepR h _ _)) (ih (L.cons 1))

private def ctr (R : Half) (a b : ℕ) : Half :=
  ones b ((ones a (R.cons 0)).cons 0)

private def passCfg (L R : Half) (a b s t : ℕ) : Cfg 18 2 :=
  ⟨3, leftTape (ones t (L.cons 0)) (ones s ((ctr R a b).cons 0))⟩

variable {bit : Fin 2} (h : Kernel M bit)

include h

private theorem b_to_c (L R : Half) (b : ℕ) :
    Reach M ⟨1, leftTape (zeros b (L.cons 1)) R⟩
      ⟨2, leftTape L ((ones b R).cons 0)⟩ := by
  refine reach_trans (scanL01 h.b0 b _ _) ?_
  rw [mkL_cons]
  exact reach_one (stepL h.b1 _ _)

private theorem g_to_c (L R : Half) (b : ℕ) :
    Reach M ⟨6, Tape.mk' ((zeros b (L.cons 1)).cons 0) (R.cons 0)⟩
      ⟨2, leftTape L ((ctr R 0 b).cons 0)⟩ := by
  rw [mk'_cons]
  refine reach_trans (reach_one (stepL h.g0 _ _)) ?_
  rw [mkL_cons]
  refine reach_trans (reach_one (stepL h.a0 _ _)) ?_
  exact b_to_c h L ((R.cons 0).cons 0) b

private theorem a_to_c (L R : Half) (b : ℕ) :
    ReachPos M ⟨0, ⟨1, L, ones (b + 1) (R.cons 0)⟩⟩
      ⟨2, leftTape L ((ctr R 0 b).cons 0)⟩ := by
  refine reachPos_trans_reach (reachPos_one (stepR h.a1 _ _)) ?_
  rw [ones_succ, mk'_cons]
  refine reach_trans (reach_one (stepR h.n1 _ _)) ?_
  refine reach_trans (scanR10 h.g1 b _ _) ?_
  rw [← zeros_succ_right, zeros_succ]
  exact g_to_c h L R b

private theorem c_to_pass (L R : Half) (a b s t : ℕ) :
    Reach M ⟨2, leftTape (ones s ((ones t (L.cons 0)).cons 0)) ((ctr R a b).cons 0)⟩
      (passCfg L R a b (s + 1) t) := by
  refine reach_trans (scanL11 h.c1 s _ _) ?_
  rw [mkL_cons]
  exact reach_one (stepL h.c0 _ _)

private theorem entry_to_pass (L R : Half) (b : ℕ) :
    ReachPos M (entryCfg L R (b + 2)) (passCfg L R 0 b 1 0) :=
  reachPos_trans_reach (a_to_c h ((L.cons 0).cons 0) R b) (c_to_pass h L R 0 b 0 0)

private theorem pass_to_f (L R : Half) (a b s t : ℕ) :
    Reach M (passCfg L R a b s (t + 1))
      ⟨5, Tape.mk' ((ones s ((ones t (L.cons 0)).cons 0)).cons 1) (ctr R a b)⟩ := by
  unfold passCfg
  rw [ones_succ t, mkL_cons]
  refine reach_trans (reach_one (stepR h.d1 _ _)) ?_
  refine reach_trans (scanR11 h.e1 s _ _) ?_
  rw [mk'_cons]
  exact reach_one (stepR h.e0 _ _)

private theorem pass_step (L R : Half) (a b s t : ℕ) :
    Reach M (passCfg L R a (b + 1) s (t + 1)) (passCfg L R (a + 1) b (s + 1) t) := by
  refine reach_trans (pass_to_f h L R a (b + 1) s t) ?_
  unfold ctr
  refine reach_trans (scanR10 h.f1 (b + 1) _ _) ?_
  rw [mk'_cons, zeros_succ]
  refine reach_trans (reach_one (stepL h.f0 _ _)) ?_
  rw [mkL_cons]
  refine reach_trans (reach_one (stepL h.a0 _ _)) ?_
  refine reach_trans (b_to_c h _ _ b) ?_
  exact c_to_pass h L R (a + 1) b s t

private theorem pass_wrap (L R : Half) (a s t : ℕ) :
    Reach M (passCfg L R a 0 s (t + 1)) (passCfg L R 0 a (s + 1) t) := by
  refine reach_trans (pass_to_f h L R a 0 s t) ?_
  unfold ctr
  rw [ones_zero, mk'_cons]
  refine reach_trans (reach_one (stepL h.f0 _ _)) ?_
  rw [mkL_cons]
  refine reach_trans (reachPos_to_reach (a_to_c h _ R a)) ?_
  exact c_to_pass h L R 0 a s t

omit h in
private theorem succ_mod_lt {k e : ℕ} (h : k % e + 1 < e) : (k + 1) % e = k % e + 1 := by
  rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < e by omega), Nat.mod_eq_of_lt h]

omit h in
private theorem succ_mod_eq {k e : ℕ} (h : k % e + 1 = e) : (k + 1) % e = 0 := by
  rcases Nat.lt_or_ge 1 e with h1 | h1
  · rw [Nat.add_mod, Nat.mod_eq_of_lt h1, h, Nat.mod_self]
  · have he : e = 1 := by omega
    subst he
    exact Nat.mod_one _

private theorem passes (L R : Half) (e s k : ℕ) : ∀ t,
    Reach M (passCfg L R 0 e s (t + k))
      (passCfg L R (k % (e + 1)) (e - k % (e + 1)) (s + k) t) := by
  induction k with
  | zero =>
    intro t
    simp only [Nat.add_zero, Nat.zero_mod, Nat.sub_zero]
    exact reach_refl _
  | succ k ih =>
    intro t
    have ht : t + (k + 1) = t + 1 + k := by omega
    rw [ht]
    refine reach_trans (ih (t + 1)) ?_
    have hlt : k % (e + 1) < e + 1 := Nat.mod_lt _ (Nat.succ_pos _)
    rcases Nat.lt_or_ge (k % (e + 1)) e with hl | hl
    · have hb : e - k % (e + 1) = (e - k % (e + 1) - 1) + 1 := by omega
      have hm : (k + 1) % (e + 1) = k % (e + 1) + 1 := succ_mod_lt (by omega)
      have e1 : e - (k % (e + 1) + 1) = e - k % (e + 1) - 1 := by omega
      rw [hm, e1, hb]
      exact pass_step h L R (k % (e + 1)) (e - k % (e + 1) - 1) (s + k) t
    · have he : k % (e + 1) = e := by omega
      have hm : (k + 1) % (e + 1) = 0 := succ_mod_eq (by omega)
      rw [hm, he, Nat.sub_self, Nat.sub_zero]
      exact pass_wrap h L R e (s + k) t

private theorem pass_to_i (L R : Half) (a b s : ℕ) :
    Reach M (passCfg L R a b s 0)
      ⟨8, Tape.mk' ((ones s (L.cons 0)).cons 0) (ctr R a b)⟩ := by
  unfold passCfg
  rw [ones_zero, mkL_cons]
  refine reach_trans (reach_one (stepR h.d0 _ _)) ?_
  refine reach_trans (scanR11 h.h1 s _ _) ?_
  rw [mk'_cons]
  exact reach_one (stepR h.h0 _ _)

private theorem end_div (L R : Half) (a s : ℕ) :
    Reach M (passCfg L R a 0 s 0)
      ⟨10, Tape.mk' (((ones s (L.cons 0)).cons 0).cons bit) (ones a (R.cons 0))⟩ := by
  refine reach_trans (pass_to_i h L R a 0 s) ?_
  unfold ctr
  rw [ones_zero, mk'_cons]
  exact reach_one (stepR h.i0 _ _)

private theorem end_next_pass (L R : Half) (a b s : ℕ) :
    Reach M (passCfg L R a (b + 1) s 0) (passCfg L R 0 (a + b) 1 s) := by
  refine reach_trans (pass_to_i h L R a (b + 1) s) ?_
  unfold ctr
  rw [ones_succ b, mk'_cons]
  refine reach_trans (reach_one (stepR h.i1 _ _)) ?_
  refine reach_trans (scanR10 h.j1 b _ _) ?_
  rw [mk'_cons]
  refine reach_trans (reach_one (stepR h.j0 _ _)) ?_
  refine reach_trans (scanR10 h.g1 a _ _) ?_
  rw [← zeros_succ b, ← zeros_add, show a + (b + 1) = a + b + 1 by omega, zeros_succ]
  refine reach_trans (g_to_c h _ R (a + b)) ?_
  exact c_to_pass h L R 0 (a + b) 0 s

omit h in
private theorem dvd_iff_mod (e t : ℕ) : (e + 1) ∣ (e + t + 2) ↔ t % (e + 1) = e := by
  have h1 : e + t + 2 = (t + 1) + (e + 1) := by omega
  rw [h1, Nat.dvd_add_self_right]
  have hlt : t % (e + 1) < e + 1 := Nat.mod_lt _ (Nat.succ_pos _)
  constructor
  · intro hd
    have h0 : (t + 1) % (e + 1) = 0 := Nat.mod_eq_zero_of_dvd hd
    rcases Nat.lt_or_ge (t % (e + 1)) e with hl | hl
    · have hm : (t + 1) % (e + 1) = t % (e + 1) + 1 := succ_mod_lt (by omega)
      omega
    · omega
  · intro hm
    exact Nat.dvd_of_mod_eq_zero (succ_mod_eq (by omega))

/-- A round tries divisor e + 1. Earlier rounds have ruled out larger proper divisors. -/
private theorem rounds (L R : Half) (e : ℕ) : ∀ t : ℕ,
    (Nat.Prime (e + t + 2) →
      Reach M (passCfg L R 0 e 1 t) (primeExitCfg bit L R (e + t + 1))) ∧
    (¬ Nat.Prime (e + t + 2) →
      (∀ d, e + 2 ≤ d → d < e + t + 2 → ¬ d ∣ (e + t + 2)) →
      ∃ k s, e + t + 2 = k + s + 2 ∧ 1 ≤ s ∧
        Reach M (passCfg L R 0 e 1 t) (compExitCfg bit L R k s)) := by
  induction e with
  | zero =>
    intro t
    have hp0 := passes h L R 0 1 t 0
    rw [Nat.zero_add, Nat.mod_one, Nat.sub_self, Nat.add_comm 1 t] at hp0
    constructor
    · intro _
      have hd := end_div h L R 0 (t + 1)
      rw [ones_zero, mk'_cons] at hd
      rw [Nat.zero_add]
      exact reach_trans hp0 hd
    · intro hnp hhi
      exfalso
      exact hnp (Nat.prime_def_lt'.mpr ⟨by omega, fun d hd1 hd2 => hhi d (by omega) hd2⟩)
  | succ e ih =>
    intro t
    have hlt_bound : t % (e + 1 + 1) < e + 1 + 1 := Nat.mod_lt _ (by omega)
    have hp0 := passes h L R (e + 1) 1 t 0
    rw [Nat.zero_add, Nat.add_comm 1 t] at hp0
    rcases Nat.lt_or_ge (t % (e + 1 + 1)) (e + 1) with hlt | hge
    · have hndvd : ¬ (e + 1 + 1) ∣ (e + 1 + t + 2) :=
        fun hd => absurd ((dvd_iff_mod (e + 1) t).1 hd) (by omega)
      have hsub : e + 1 - t % (e + 1 + 1) = (e - t % (e + 1 + 1)) + 1 := by omega
      rw [hsub] at hp0
      have hnext := end_next_pass h L R (t % (e + 1 + 1)) (e - t % (e + 1 + 1)) (t + 1)
      rw [show t % (e + 1 + 1) + (e - t % (e + 1 + 1)) = e by omega] at hnext
      have hstep := reach_trans hp0 hnext
      have hrec := ih (t + 1)
      rw [show e + (t + 1) = e + 1 + t by omega] at hrec
      constructor
      · intro hp
        exact reach_trans hstep (hrec.1 hp)
      · intro hnp hhi
        have hhi' : ∀ d, e + 2 ≤ d → d < e + 1 + t + 2 → ¬ d ∣ (e + 1 + t + 2) := by
          intro d hd1 hd2
          rcases Nat.eq_or_lt_of_le hd1 with rfl | hgt
          · exact hndvd
          · exact hhi d (by omega) hd2
        obtain ⟨k, s, hk, hs, hc⟩ := hrec.2 hnp hhi'
        exact ⟨k, s, hk, hs, reach_trans hstep hc⟩
    · have hmod : t % (e + 1 + 1) = e + 1 := by omega
      have hdvd : (e + 1 + 1) ∣ (e + 1 + t + 2) := (dvd_iff_mod (e + 1) t).2 hmod
      rw [hmod, Nat.sub_self] at hp0
      constructor
      · intro hp
        exfalso
        exact (Nat.prime_def_lt'.mp hp).2 (e + 1 + 1) (by omega) (by omega) hdvd
      · intro _ _
        have hd := end_div h L R (e + 1) (t + 1)
        rw [ones_succ e, mk'_cons] at hd
        exact ⟨e, t + 1, by omega, by omega, reach_trans hp0 hd⟩

theorem kernel_prime (L R : Half) {p : ℕ} (hp : Nat.Prime p) :
    ReachPos M (entryCfg L R p) (primeExitCfg bit L R (p - 1)) := by
  have hp2 : 2 ≤ p := hp.two_le
  obtain ⟨b, rfl⟩ : ∃ b, p = b + 2 := ⟨p - 2, by omega⟩
  exact reachPos_trans_reach (entry_to_pass h L R b) ((rounds h L R b 0).1 hp)

theorem kernel_composite (L R : Half) {p : ℕ} (hp2 : 2 ≤ p) (hnp : ¬ Nat.Prime p) :
    ∃ e s, p = e + s + 2 ∧ 1 ≤ s ∧ ReachPos M (entryCfg L R p) (compExitCfg bit L R e s) := by
  obtain ⟨b, rfl⟩ : ∃ b, p = b + 2 := ⟨p - 2, by omega⟩
  obtain ⟨e, s, he, hs, hc⟩ := (rounds h L R b 0).2 hnp (fun _ hd1 hd2 => by omega)
  exact ⟨e, s, he, hs, reachPos_trans_reach (entry_to_pass h L R b) hc⟩


end TMKernel
