import Std.Data.HashSet.Lemmas

namespace Leanclove.Set

open Std
open scoped Std.HashSet
variable {α : Type} [BEq α] [Hashable α]

/-- Insert a value, retaining an existing equal key. -/
def conj (s : HashSet α) (x : α) := s.insert x

/-- Remove a value, ignoring absent keys. -/
def disj (s : HashSet α) (x : α) := s.erase x

/-- All keys in either set, counting shared keys once. -/
def union (a b : HashSet α) := a ∪ b

/-- Only keys present in both sets. -/
def intersection (a b : HashSet α) := a ∩ b

/-- Keys in the first set absent from the second. -/
def difference (a b : HashSet α) := a \ b

/-- Test inclusion. The empty set is a subset of every set. -/
def subset? (a b : HashSet α) := a.all b.contains

variable [LawfulBEq α] {x y : α} {a b c : HashSet α}

@[simp] theorem mem_conj : x ∈ conj a y ↔ y = x ∨ x ∈ a := by
  simp [conj, HashSet.mem_insert]

@[simp] theorem mem_disj : x ∈ disj a y ↔ y ≠ x ∧ x ∈ a := by
  simp [disj, HashSet.mem_erase]

@[simp] theorem mem_union : x ∈ union a b ↔ x ∈ a ∨ x ∈ b := HashSet.mem_union_iff

@[simp] theorem mem_intersection : x ∈ intersection a b ↔ x ∈ a ∧ x ∈ b :=
  HashSet.mem_inter_iff

@[simp] theorem mem_difference : x ∈ difference a b ↔ x ∈ a ∧ x ∉ b :=
  HashSet.mem_diff_iff

@[simp] theorem subset_iff : subset? a b ↔ ∀ z ∈ a, z ∈ b := by
  simp [subset?, HashSet.all_eq_true_iff_forall_mem]

theorem subset_trans (h : subset? a b) (k : subset? b c) : subset? a c :=
  subset_iff.mpr fun z hz => subset_iff.mp k z (subset_iff.mp h z hz)

variable (a b c)

theorem union_self : union a a ~m a := by
  simp [HashSet.equiv_iff_forall_mem_iff]

theorem intersection_self : intersection a a ~m a := by
  simp [HashSet.equiv_iff_forall_mem_iff]

theorem union_comm : union a b ~m union b a := by
  simp [HashSet.equiv_iff_forall_mem_iff, or_comm]

theorem union_assoc : union (union a b) c ~m union a (union b c) := by
  simp [HashSet.equiv_iff_forall_mem_iff, or_assoc]

theorem intersection_comm : intersection a b ~m intersection b a := by
  simp [HashSet.equiv_iff_forall_mem_iff, and_comm]

theorem intersection_assoc : intersection (intersection a b) c ~m intersection a (intersection b c) := by
  simp [HashSet.equiv_iff_forall_mem_iff, and_assoc]

theorem difference_self : difference a a ~m ∅ := by
  simp [HashSet.equiv_iff_forall_mem_iff]

theorem difference_union_intersection : union (difference a b) (intersection a b) ~m a := by
  apply HashSet.equiv_iff_forall_mem_iff.mpr
  intro z
  by_cases h : z ∈ b <;> simp [h]

theorem disj_conj (z : α) : disj (conj a z) z ~m disj a z := by
  apply HashSet.equiv_iff_forall_mem_iff.mpr
  intro w
  by_cases h : z = w <;> simp [h]

end Leanclove.Set
