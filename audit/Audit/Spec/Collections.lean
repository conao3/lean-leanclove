import Leanclove.Set
import Leanclove.Str
import Leanclove.Transducer

namespace Audit

open Leanclove
open Std (HashSet)

def combined (xs ys : List Int) (x : Int) : Bool :=
  (Set.union (HashSet.ofList xs) (HashSet.ofList ys)).contains x

theorem combined_mem (xs ys : List Int) (x : Int) :
    combined xs ys x ↔ x ∈ xs ∨ x ∈ ys := by
  simp [combined, HashSet.mem_ofList]

def common (xs ys : List Int) (x : Int) : Bool :=
  (Set.intersection (HashSet.ofList xs) (HashSet.ofList ys)).contains x

theorem common_mem (xs ys : List Int) (x : Int) :
    common xs ys x ↔ x ∈ xs ∧ x ∈ ys := by
  simp [common, HashSet.mem_ofList]

def remaining (xs ys : List Int) (x : Int) : Bool :=
  (Set.difference (HashSet.ofList xs) (HashSet.ofList ys)).contains x

theorem remaining_mem (xs ys : List Int) (x : Int) :
    remaining xs ys x ↔ x ∈ xs ∧ x ∉ ys := by
  simp [remaining, HashSet.mem_ofList]

def included (xs ys : List Int) : Bool :=
  Set.subset? (HashSet.ofList xs) (HashSet.ofList ys)

theorem included_eq (xs ys : List Int) : included xs ys = xs.all ys.contains := by
  apply Bool.eq_iff_iff.mpr
  simp [included, HashSet.mem_ofList]

def updated (xs : List Int) (x y z : Int) : Bool :=
  (Set.disj (Set.conj (HashSet.ofList xs) x) y).contains z

theorem updated_mem (xs : List Int) (x y z : Int) :
    updated xs x y z ↔ y ≠ z ∧ (x = z ∨ z ∈ xs) := by
  simp [updated, HashSet.mem_ofList]

def pipeline (n : Nat) (xs : List Int) : List Int :=
  Transducer.into [] (Transducer.comp (Transducer.map (· + 1))
    (Transducer.comp (Transducer.filter (· > 0))
      (Transducer.comp Transducer.dedupe (Transducer.take n)))) xs

theorem pipeline_eq (n : Nat) (xs : List Int) :
    pipeline n xs = (Leanclove.dedupe ((xs.map (· + 1)).filter (· > 0))).take n := by
  simp [pipeline, Transducer.into_eq_append]

def trimmed (s : String) : List Char := (Str.trim s).toList

theorem trimmed_eq (s : String) : trimmed s =
    ((s.toList.dropWhile Str.whitespace).reverse.dropWhile Str.whitespace).reverse :=
  Str.trim_toList s

def blank (s : String) : Bool := Str.blank? s

theorem blank_iff (s : String) : blank s ↔ ∀ c ∈ s.toList, Str.whitespace c :=
  Str.blank_iff s

def fields (s : String) : String :=
  Str.join ":" (Str.split s ",")

theorem fields_eq (s : String) : fields s =
    if s = "" then "" else ":".intercalate ((s.splitOn ",").reverse.dropWhile String.isEmpty).reverse := by
  by_cases h : s = ""
  · simp [fields, h]
  · simp [fields, Str.split_literal h (by decide : "," ≠ ""), h, Str.join]

def normalized (s : String) : List Char :=
  (Str.lower (Str.upper (Str.replace s " " "_"))).toList

theorem normalized_eq (s : String) : normalized s =
    (Str.join "_" (s.splitOn " ")).toList.map (Char.toLower ∘ Char.toUpper) := by
  simp [normalized, Str.replace_literal _ _ _ (by decide : " " ≠ ""), List.map_map]

end Audit
