import Leanclove.Function

/-!
`Int` instances of the public functions of `Leanclove.Function`, with the library laws that `#assay`
checks against wrong replacements of each instance.
-/

namespace Audit

def identity (x : Int) : Int := Leanclove.identity x
theorem identity_apply (x : Int) : identity x = x := Leanclove.identity_apply x

def constantly (x y : Int) : Int := Leanclove.constantly x y
theorem constantly_apply (x y : Int) : constantly x y = x := Leanclove.constantly_apply x y

def comp (f g : Int → Int) (x : Int) : Int := Leanclove.comp f g x
theorem comp_apply (f g : Int → Int) (x : Int) : comp f g x = f (g x) := Leanclove.comp_apply f g x

def fixFirst (f : Int → Int → Int) (x y : Int) : Int := Leanclove.partial f x y
theorem partial_apply (f : Int → Int → Int) (x y : Int) : fixFirst f x y = f x y :=
  Leanclove.partial_apply f x y

def complement (p : Int → Bool) (x : Int) : Bool := Leanclove.complement p x
theorem complement_apply (p : Int → Bool) (x : Int) : complement p x = !(p x) :=
  Leanclove.complement_apply p x

def fnil (f : Int → Int) (fallback : Int) (x : Option Int) : Int := Leanclove.fnil f fallback x
theorem fnil_none (f : Int → Int) (fallback : Int) : fnil f fallback none = f fallback :=
  Leanclove.fnil_none f fallback
theorem fnil_some (f : Int → Int) (fallback x : Int) : fnil f fallback (some x) = f x :=
  Leanclove.fnil_some f fallback x

def juxt (f g : Int → Int) (x : Int) : List Int := Leanclove.juxt [f, g] x
theorem juxt_cons (f g : Int → Int) (x : Int) : juxt f g x = [f x, g x] := by
  simp [juxt]

end Audit
