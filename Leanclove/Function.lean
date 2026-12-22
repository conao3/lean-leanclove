namespace Leanclove

universe u v w x

/-- Return `x` unchanged. -/
def identity {α : Type u} (x : α) : α := x

/-- Return a unary function that ignores its argument and yields `x`. -/
def constantly {α : Type u} {β : Type v} (x : α) (_ : β) : α := x

/-- Compose two unary functions `f` and `g` so `comp f g x = f (g x)`. -/
def comp {β : Type u} {γ : Type v} {α : Type w} (f : β → γ) (g : α → β) (x : α) : γ := f (g x)

/-- Fix the first argument `x` of a binary function `f`. -/
def «partial» {α : Type u} {β : Type v} {γ : Type w} (f : α → β → γ) (x : α) : β → γ := f x

/-- Negate the `Bool` result of predicate `p`. -/
def complement {α : Type u} (p : α → Bool) (x : α) : Bool := !(p x)

/-- Wrap `f` so `none` is replaced with `fallback` before calling `f`. -/
def fnil {α : Type u} {β : Type v} (f : α → β) (fallback : α) (x : Option α) : β := f (x.getD fallback)

/-- Apply each function in `fs` to `x` and collect the results in order. -/
def juxt {α : Type u} {β : Type v} (fs : List (α → β)) (x : α) : List β := fs.map fun f => f x

@[simp] theorem identity_apply {α : Type u} (x : α) : identity x = x := rfl

@[simp] theorem comp_apply {β : Type u} {γ : Type v} {α : Type w}
    (f : β → γ) (g : α → β) (x : α) : comp f g x = f (g x) := rfl

@[simp] theorem comp_identity {α : Type u} {β : Type v} (f : α → β) : comp f identity = f := rfl
@[simp] theorem identity_comp {α : Type u} {β : Type v} (f : α → β) : comp identity f = f := rfl
theorem comp_assoc {γ : Type u} {δ : Type v} {β : Type w} {α : Type x}
    (f : γ → δ) (g : β → γ) (h : α → β) :
    comp (comp f g) h = comp f (comp g h) := rfl

@[simp] theorem constantly_apply {α : Type u} {β : Type v} (x : α) (y : β) :
    constantly x y = x := rfl
@[simp] theorem partial_apply {α : Type u} {β : Type v} {γ : Type w}
    (f : α → β → γ) (x : α) (y : β) :
    Leanclove.«partial» f x y = f x y := rfl

@[simp] theorem complement_apply {α : Type u} (p : α → Bool) (x : α) :
    complement p x = !(p x) := rfl

@[simp] theorem complement_complement {α : Type u} (p : α → Bool) :
    complement (complement p) = p := by
  funext x
  simp

@[simp] theorem fnil_none {α : Type u} {β : Type v} (f : α → β) (fallback : α) :
    fnil f fallback none = f fallback := rfl
@[simp] theorem fnil_some {α : Type u} {β : Type v} (f : α → β) (fallback x : α) :
    fnil f fallback (Option.some x) = f x := rfl

@[simp] theorem juxt_nil {α : Type u} {β : Type v} (x : α) :
    juxt ([] : List (α → β)) x = [] := rfl
@[simp] theorem juxt_cons {α : Type u} {β : Type v} (f : α → β) (fs : List (α → β)) (x : α) :
    juxt (f :: fs) x = f x :: juxt fs x := rfl

@[simp] theorem length_juxt {α : Type u} {β : Type v} (fs : List (α → β)) (x : α) :
    (juxt fs x).length = fs.length :=
  List.length_map _

theorem getElem?_juxt {α : Type u} {β : Type v} (fs : List (α → β)) (x : α) (i : Nat) :
    (juxt fs x)[i]? = (fs[i]?).map fun f => f x :=
  List.getElem?_map

end Leanclove
