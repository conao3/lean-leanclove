import Leanclove.Seq

namespace Leanclove

variable {α β γ ρ : Type}

/-- A reduction with private state, early termination and a final projection. -/
structure Reducer (α ρ : Type) where
  State : Type
  init : State
  step : State → α → State
  done : State → Bool
  finish : State → ρ

/-- Consume input until exhausted or stopped, then finish exactly once. -/
def Reducer.run (r : Reducer α ρ) (s : r.State) : List α → ρ
  | [] => r.finish s
  | x :: xs => if r.done s then r.finish s else r.run (r.step s x) xs

theorem Reducer.stopped (r : Reducer α ρ) (s : r.State) (xs : List α) (h : r.done s) :
    r.run s xs = r.finish s := by cases xs <;> simp [run, h]

/-- Transform any downstream reducer, with a proof of the corresponding list semantics. -/
structure Transducer (α β : Type) where
  eager : List α → List β
  apply : {ρ : Type} → Reducer β ρ → Reducer α ρ
  fusion : ∀ {ρ : Type} (r : Reducer β ρ) (xs : List α),
    (apply r).run (apply r).init xs = r.run r.init (eager xs)

namespace Transducer

/-- Compose stages in input order. Each reduction starts with fresh state. -/
def comp (a : Transducer α β) (b : Transducer β γ) : Transducer α γ where
  eager xs := b.eager (a.eager xs)
  apply r := a.apply (b.apply r)
  fusion r xs := (a.fusion (b.apply r) xs).trans (b.fusion r _)

private def mapped (f : α → β) (r : Reducer β ρ) : Reducer α ρ :=
  ⟨r.State, r.init, fun s x => r.step s (f x), r.done, r.finish⟩

/-- Transform each input before passing it downstream. -/
def map (f : α → β) : Transducer α β where
  eager := List.map f
  apply r := mapped f r
  fusion r xs := by
    change (mapped f r).run r.init xs = _
    generalize r.init = s
    induction xs generalizing s with
    | nil => rfl
    | cons x xs ih =>
      cases h : r.done s <;> simp [mapped, Reducer.run, h] at ih ⊢
      apply ih

private def filtered (p : α → Bool) (r : Reducer α ρ) : Reducer α ρ :=
  ⟨r.State, r.init, fun s x => if p x then r.step s x else s, r.done, r.finish⟩

/-- Pass only matching values downstream. Rejected values consume no downstream state. -/
def filter (p : α → Bool) : Transducer α α where
  eager := List.filter p
  apply r := filtered p r
  fusion r xs := by
    change (filtered p r).run r.init xs = _
    generalize r.init = s
    induction xs generalizing s with
    | nil => rfl
    | cons x xs ih =>
      by_cases h : r.done s
      · rw [r.stopped s _ h]
        simp [filtered, Reducer.run, h]
      · simp [filtered] at ih
        cases hp : p x <;> simp [filtered, Reducer.run, h, hp, ih]

private def bounded (r : Reducer α ρ) (n : Nat) : Reducer α ρ where
  State := Nat × r.State
  init := (n, r.init)
  step s x := (s.1 - 1, r.step s.2 x)
  done s := s.1 == 0 || r.done s.2
  finish s := r.finish s.2

private theorem bounded_run (r : Reducer α ρ) (n k : Nat) (s : r.State) (xs : List α) :
    (bounded r n).run (k, s) xs = r.run s (xs.take k) := by
  induction xs generalizing k s with
  | nil => cases k <;> rfl
  | cons x xs ih =>
    cases k with
    | zero => simp [Reducer.run, bounded]
    | succ k =>
      simp [bounded, Reducer.run] at ih ⊢
      rw [ih]

/-- Stop after the first n values reaching this stage. Zero stops immediately. -/
def take (n : Nat) : Transducer α α where
  eager := List.take n
  apply r := bounded r n
  fusion r xs := bounded_run r n n r.init xs

private def distinctRuns [BEq α] (r : Reducer α ρ) : Reducer α ρ where
  State := Option α × r.State
  init := (none, r.init)
  step s x := if s.1.any (· == x) then s else (Option.some x, r.step s.2 x)
  done s := r.done s.2
  finish s := r.finish s.2

private theorem runs_after [BEq α] (r : Reducer α ρ) (s : r.State) (x : α) (xs : List α) :
    (distinctRuns r).run (Option.some x, s) xs =
      r.run s (Leanclove.dedupe (x :: xs)).tail := by
  induction xs generalizing x s with
  | nil => rfl
  | cons y ys ih =>
    rw [dedupe_cons_cons]
    by_cases h : r.done s
    · rw [r.stopped s _ h]
      simp [distinctRuns, Reducer.run, h]
    · cases he : x == y <;> simp [distinctRuns, h, he, Leanclove.dedupe, Reducer.run] at ih ⊢
      all_goals apply ih

/-- Keep the first value of each consecutive run, comparing with the last emitted value. -/
def dedupe [BEq α] : Transducer α α where
  eager := Leanclove.dedupe
  apply r := distinctRuns r
  fusion r xs := by
    cases xs with
    | nil => rfl
    | cons x xs =>
      have h := runs_after r (r.step r.init x) x xs
      simp [distinctRuns, Reducer.run, Leanclove.dedupe] at h ⊢
      rw [h]

@[simp] theorem eager_comp (a : Transducer α β) (b : Transducer β γ) (xs : List α) :
    (comp a b).eager xs = b.eager (a.eager xs) := rfl

@[simp] theorem eager_map (f : α → β) (xs : List α) :
    (map f).eager xs = xs.map f := rfl

@[simp] theorem eager_filter (p : α → Bool) (xs : List α) :
    (filter p).eager xs = xs.filter p := rfl

@[simp] theorem eager_take (n : Nat) (xs : List α) :
    (take n).eager xs = xs.take n := rfl

@[simp] theorem eager_dedupe [BEq α] (xs : List α) :
    dedupe.eager xs = Leanclove.dedupe xs := rfl

private def foldReducer (f : ρ → β → ρ) (z : ρ) : Reducer β ρ :=
  ⟨ρ, z, f, fun _ => false, id⟩

/-- Fold transformed values in one traversal. Empty output returns z. -/
def transduce (t : Transducer α β) (f : ρ → β → ρ) (z : ρ) (xs : List α) : ρ :=
  (t.apply (foldReducer f z)).run (t.apply (foldReducer f z)).init xs

theorem transduce_eq_foldl (t : Transducer α β) (f : ρ → β → ρ) (z : ρ) (xs : List α) :
    transduce t f z xs = (t.eager xs).foldl f z := by
  rw [transduce, t.fusion]
  suffices ∀ (ys : List β) (s : ρ), (foldReducer f z).run s ys = ys.foldl f s from
    this _ z
  intro ys s
  induction ys generalizing s with
  | nil => rfl
  | cons x xs ih => exact ih (f s x)

/-- Append outputs in input order to a list, preserving the initial list for empty output. -/
def into (initial : List β) (t : Transducer α β) (xs : List α) : List β :=
  (transduce t (fun acc x => x :: acc) initial.reverse xs).reverse

theorem into_eq_append (initial : List β) (t : Transducer α β) (xs : List α) :
    into initial t xs = initial ++ t.eager xs := by
  simp [into, transduce_eq_foldl]

end Transducer
end Leanclove
