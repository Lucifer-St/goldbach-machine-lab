import Std

/- The checkpoint argument in LC18NoCycle, stripped of arithmetic, alphabets
   and machine size. In particular, "does not halt" alone would not suffice. -/
namespace Orbit

variable {α : Type} {f : α → Option α} {x y z : α} {i j : Nat}

def run (step : α → Option α) (start : α) : Nat → Option α
  | 0 => some start
  | t+1 => (run step start t).bind step

theorem append (h : run f x i = some y) (j : Nat) :
    run f x (i+j) = run f y j := by
  induction j with
  | zero => exact h
  | succ j ih => exact congrArg (fun a : Option α => a.bind f) ih

/-- An infinite tail of distinct landmarks cannot fit in a bounded prefix. -/
private theorem escape (C : Nat → α) (inj : ∀ m n, C m = C n → m = n)
    (b k : Nat) : ∃ n, k ≤ n ∧ ∀ t, t < b → run f x t ≠ some (C n) := by
  induction b generalizing k with
  | zero => exact ⟨k, Nat.le_refl _, by intro t ht; omega⟩
  | succ b ih =>
    by_cases h : ∃ m, run f x b = some (C m)
    · obtain ⟨m, hm⟩ := h
      obtain ⟨n, hn, a⟩ := ih (k+m+1)
      refine ⟨n, by omega, ?_⟩
      intro t ht eq
      by_cases tb : t < b
      · exact a t tb eq
      · rw [show t = b by omega, hm] at eq
        have := inj m n (Option.some.inj eq)
        omega
    · obtain ⟨n, hn, a⟩ := ih k
      refine ⟨n, hn, ?_⟩
      intro t ht eq
      by_cases tb : t < b
      · exact a t tb eq
      · rw [show t = b by omega] at eq
        exact h ⟨n,eq⟩

theorem noRepeat (C : Nat → α) (inj : ∀ m n, C m = C n → m = n)
    (all : ∀ n, ∃ t, run f x t = some (C n))
    (a : run f x i = some z) (b : run f x j = some z) : i = j := by
  suffices ban : ∀ u v, run f x u = some z → run f x v = some z → u ≥ v by
    have := ban i j a b
    have := ban j i b a
    omega
  intro u v hu hv
  apply Nat.le_of_not_lt
  intro lt
  obtain ⟨n, _, miss⟩ := escape (f := f) (x := x) C inj v 0
  obtain ⟨t, hit⟩ := all n
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases small : t < v
    · exact miss t small hit
    · rw [show t = v+(t-v) by omega, append hv] at hit
      exact ih (u+(t-v)) (by omega) ((append hu _).trans hit)

/-- Two forward prefixes intersecting at z force both the order and
    the exact offset of a required later checkpoint. -/
theorem forcedDelay (C : Nat → α) (inj : ∀ m n, C m = C n → m = n)
    (all : ∀ n, ∃ t, run f x t = some (C n))
    (later : ∃ r, 0 < r ∧ run f x r = some y)
    (a : run f x i = some z) (b : run f y j = some z) :
    j < i ∧ run f x (i-j) = some y := by
  obtain ⟨r, pos, hit⟩ := later
  have := noRepeat C inj all a ((append hit j).trans b)
  exact ⟨by omega, by rw [show i-j = r by omega]; exact hit⟩

theorem counter (C : Nat → α) (inj : ∀ m n, C m = C n → m = n)
    (law : ∀ n, ∃ r, 0 < r ∧ run f (C n) r = some (C (n+1)))
    (k : Nat) (a : run f (C k) i = some z) (b : run f (C (k+1)) j = some z) :
    j < i ∧ run f (C k) (i-j) = some (C (k+1)) := by
  apply forcedDelay (fun n => C (k+n)) _ _ (law k) a b
  · intro m n eq
    have := inj _ _ eq
    omega
  · intro n
    induction n with
    | zero => exact ⟨0,rfl⟩
    | succ n ih =>
      obtain ⟨t, hit⟩ := ih
      obtain ⟨r, _, next⟩ := law (k+n)
      exact ⟨t+r, (append hit r).trans next⟩

#print axioms counter
end Orbit
