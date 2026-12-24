import Std.Data.HashMap

namespace Leanclove

open Std (HashMap)

section
variable {κ α : Type _} [BEq κ] [Hashable κ]

/-- Look up `key` in `m`, returning `none` when absent (no default-value argument). -/
def get (m : HashMap κ α) (key : κ) : Option α := m[key]?

/-- Insert or replace a single `key`/`value` entry in `m` (replaces an equivalent stored key). -/
def assoc (m : HashMap κ α) (key : κ) (value : α) : HashMap κ α := m.insert key value

/-- Remove a single `key` from `m`. -/
def dissoc (m : HashMap κ α) (key : κ) : HashMap κ α := m.erase key

/-- Pass the old value (or `none`) to the callback and store its result, looking `key` up once
(replaces an equivalent stored key, like `assoc`). -/
def update (m : HashMap κ α) (key : κ) (f : Option α → α) : HashMap κ α :=
  m.alter key fun old => Option.some (f old)

/-- Combine two maps (binary merge), preferring the right map on collisions. -/
def merge (left right : HashMap κ α) : HashMap κ α := left ∪ right

private def insertSelected (m acc : HashMap κ α) (key : κ) : HashMap κ α :=
  match m.getKey? key, get m key with
  | Option.some storedKey, Option.some value => assoc acc storedKey value
  | _, _ => acc

/-- Build a map containing only entries whose keys appear in `keys`, preserving the original stored key under non-lawful `BEq`. -/
def selectKeys (m : HashMap κ α) (keys : List κ) : HashMap κ α :=
  keys.foldl (insertSelected m) ∅

/-- Pair `keys` with `values` into a map, stopping at the shorter list and keeping the last value on duplicate keys. -/
def zipmap (keys : List κ) (values : List α) : HashMap κ α :=
  HashMap.ofList (keys.zip values)

theorem get_eq_getElem? (m : HashMap κ α) (key : κ) : get m key = m[key]? := rfl
theorem assoc_eq_insert (m : HashMap κ α) (key : κ) (value : α) :
    assoc m key value = m.insert key value := rfl
theorem dissoc_eq_erase (m : HashMap κ α) (key : κ) : dissoc m key = m.erase key := rfl
theorem update_eq_alter (m : HashMap κ α) (key : κ) (f : Option α → α) :
    update m key f = m.alter key fun old => Option.some (f old) := rfl
theorem merge_eq_union (left right : HashMap κ α) : merge left right = left ∪ right := rfl
theorem zipmap_eq_ofList_zip (keys : List κ) (values : List α) :
    zipmap keys values = HashMap.ofList (keys.zip values) := rfl

@[simp] theorem get_empty (key : κ) : get (∅ : HashMap κ α) key = none :=
  HashMap.getElem?_empty

theorem get_assoc [EquivBEq κ] [LawfulHashable κ] (m : HashMap κ α) (key query : κ) (value : α) :
    get (assoc m key value) query = if key == query then Option.some value else get m query :=
  HashMap.getElem?_insert

@[simp] theorem get_assoc_self [EquivBEq κ] [LawfulHashable κ] (m : HashMap κ α) (key : κ) (value : α) :
    get (assoc m key value) key = Option.some value :=
  HashMap.getElem?_insert_self

theorem get_dissoc [EquivBEq κ] [LawfulHashable κ] (m : HashMap κ α) (key query : κ) :
    get (dissoc m key) query = if key == query then none else get m query :=
  HashMap.getElem?_erase

@[simp] theorem get_dissoc_self [EquivBEq κ] [LawfulHashable κ] (m : HashMap κ α) (key : κ) :
    get (dissoc m key) key = none :=
  HashMap.getElem?_erase_self

@[simp] theorem get_update [EquivBEq κ] [LawfulHashable κ] (m : HashMap κ α) (key : κ) (f : Option α → α) :
    get (update m key f) key = Option.some (f (get m key)) :=
  HashMap.getElem?_alter_self

theorem get_update_query [EquivBEq κ] [LawfulHashable κ] (m : HashMap κ α) (key query : κ) (f : Option α → α) :
    get (update m key f) query =
      if key == query then Option.some (f (get m key)) else get m query :=
  HashMap.getElem?_alter

theorem getKey?_update [EquivBEq κ] [LawfulHashable κ] (m : HashMap κ α) (key query : κ)
    (f : Option α → α) :
    (update m key f).getKey? query = if key == query then Option.some key else m.getKey? query := by
  simp [update, HashMap.getKey?_alter]

/-- `update` holds the same entries, stored keys included, as looking up and then inserting. -/
theorem update_equiv_assoc [EquivBEq κ] [LawfulHashable κ] (m : HashMap κ α) (key : κ)
    (f : Option α → α) : (update m key f).Equiv (assoc m key (f (get m key))) := by
  refine .of_forall_getKey_eq_of_forall_getElem?_eq (fun k hk hk' => ?_) fun k => ?_
  · apply Option.some.inj
    rw [← HashMap.getKey?_eq_some_getKey, ← HashMap.getKey?_eq_some_getKey, getKey?_update,
      assoc_eq_insert, HashMap.getKey?_insert]
  · exact (get_update_query m key k f).trans (get_assoc m key k _).symm

theorem get_merge [EquivBEq κ] [LawfulHashable κ] (left right : HashMap κ α) (key : κ) :
    get (merge left right) key = (get right key).or (get left key) :=
  HashMap.getElem?_union

private theorem get_congr [EquivBEq κ] [LawfulHashable κ] (m : HashMap κ α) {a b : κ}
    (h : (a == b) = true) : get m a = get m b :=
  HashMap.getElem?_congr h

private theorem get_insertSelected [EquivBEq κ] [LawfulHashable κ]
    (m acc : HashMap κ α) (k key : κ) :
    get (insertSelected m acc k) key =
      if k == key then (get m key).or (get acc key) else get acc key := by
  cases hk : m.getKey? k with
  | none =>
    have hv : get m k = none :=
      HashMap.getElem?_eq_none fun hmem => by simp [HashMap.getKey?_eq_some_getKey hmem] at hk
    rw [insertSelected, hk]
    by_cases h : (k == key) = true
    · simp [h, ← get_congr m h, hv]
    · simp [h]
  | some storedKey =>
    have hmem : k ∈ m := HashMap.mem_iff_isSome_getKey?.mpr (by simp [hk])
    have hsk : (storedKey == k) = true := by simpa [hk] using HashMap.getKey?_beq (m := m) (k := k)
    have hskey : (storedKey == key) = (k == key) := BEq.congr_left hsk
    cases hv : get m k with
    | none => simp [get, HashMap.getElem?_eq_some_getElem hmem] at hv
    | some value =>
      simp only [insertSelected, hk, hv, get_assoc, hskey]
      by_cases h : (k == key) = true
      · simp [h, ← get_congr m h, hv]
      · simp [h]

theorem get_selectKeys [EquivBEq κ] [LawfulHashable κ] (m : HashMap κ α) (keys : List κ) (key : κ) :
    get (selectKeys m keys) key = if keys.contains key then get m key else none := by
  have get_fold (acc : HashMap κ α) :
      get (keys.foldl (insertSelected m) acc) key =
        if keys.contains key then (get m key).or (get acc key) else get acc key := by
    induction keys generalizing acc with
    | nil => rfl
    | cons k keys ih =>
      rw [List.foldl_cons, ih, get_insertSelected, List.contains_cons]
      rw [BEq.comm (a := key) (b := k)]
      by_cases hk : (k == key) = true <;> by_cases ht : keys.contains key = true <;>
        cases hv : get m key <;> simp_all
  simpa [selectKeys, get, Option.or_none] using get_fold ∅

private theorem getKey?_insertSelected [EquivBEq κ] [LawfulHashable κ]
    (m acc : HashMap κ α) (k key : κ) :
    (insertSelected m acc k).getKey? key =
      if k == key then (m.getKey? key).or (acc.getKey? key) else acc.getKey? key := by
  cases hk : m.getKey? k with
  | none =>
    rw [insertSelected, hk]
    by_cases h : (k == key) = true
    · have hkey : m.getKey? key = none := by
        rw [← HashMap.getKey?_congr h, hk]
      simp [h, hkey]
    · simp [h]
  | some storedKey =>
    have hmem : k ∈ m := HashMap.mem_iff_isSome_getKey?.mpr (by simp [hk])
    have hisSome : (get m k).isSome = true := HashMap.mem_iff_isSome_getElem?.mp hmem
    cases hv : get m k with
    | none => simp [hv] at hisSome
    | some value =>
      have hbeq_all := HashMap.getKey?_beq (m := m) (k := k)
      rw [hk] at hbeq_all
      have hsk : (storedKey == k) = true := by simpa using hbeq_all
      simp only [insertSelected, hk, hv, assoc_eq_insert, HashMap.getKey?_insert]
      by_cases h : (k == key) = true
      · have hskey : (storedKey == key) = true := BEq.trans hsk h
        have hmkey : m.getKey? key = Option.some storedKey := by
          rw [← HashMap.getKey?_congr h, hk]
        simp [h, hskey, hmkey]
      · have hskey : ¬ ((storedKey == key) = true) := fun hs =>
          h (BEq.trans (BEq.symm hsk) hs)
        simp [h, hskey]

theorem getKey?_selectKeys [EquivBEq κ] [LawfulHashable κ]
    (m : HashMap κ α) (keys : List κ) (key : κ) :
    (selectKeys m keys).getKey? key = if keys.contains key then m.getKey? key else none := by
  have getKey?_fold (acc : HashMap κ α) :
      (keys.foldl (insertSelected m) acc).getKey? key =
        if keys.contains key then (m.getKey? key).or (acc.getKey? key) else acc.getKey? key := by
    induction keys generalizing acc with
    | nil => rfl
    | cons k keys ih =>
      rw [List.foldl_cons, ih, getKey?_insertSelected, List.contains_cons]
      have hcomm : (key == k) = (k == key) := by
        cases h1 : key == k <;> cases h2 : k == key
        · rfl
        · exact False.elim (Bool.false_ne_true (h1 ▸ BEq.symm h2))
        · exact False.elim (Bool.false_ne_true (h2 ▸ BEq.symm h1))
        · rfl
      rw [hcomm]
      by_cases hk : (k == key) = true <;> by_cases ht : keys.contains key = true <;>
        cases hm : m.getKey? key <;> simp_all
  simpa [selectKeys, HashMap.getKey?_empty, Option.or_none] using getKey?_fold ∅

/-- Look up the last matching key-value pair; elements beyond the shorter input are ignored. -/
theorem get_zipmap [EquivBEq κ] [LawfulHashable κ] (keys : List κ) (values : List α) (key : κ) :
    get (zipmap keys values) key =
      (keys.zip values).findSomeRev? fun (k, v) => if k == key then Option.some v else none := by
  rw [zipmap, HashMap.ofList_eq_insertMany_empty, get, HashMap.getElem?_insertMany_list]
  simp

theorem get_zipmap_of_mem [EquivBEq κ] [LawfulHashable κ] {keys : List κ} {values : List α}
    {key : κ} {value : α}
    (distinctKeys : (keys.zip values).Pairwise fun a b => (a.1 == b.1) = false)
    (h : (key, value) ∈ keys.zip values) :
    get (zipmap keys values) key = Option.some value :=
  HashMap.getElem?_ofList_of_mem (beq_self_eq_true _) distinctKeys h

end

section
variable {α κ : Type _} [BEq κ] [Hashable κ]

/-- Group values without changing their relative order within a group. -/
def groupBy (f : α → κ) (xs : List α) : HashMap κ (List α) :=
  xs.foldr (fun x m => update m (f x) fun group => x :: group.getD []) ∅

theorem getD_groupBy [EquivBEq κ] [LawfulHashable κ] (f : α → κ) (xs : List α) (key : κ) :
    (get (groupBy f xs) key).getD [] = xs.filter fun x => f x == key := by
  induction xs with
  | nil => simp [groupBy]
  | cons x xs ih =>
    change (get (update (groupBy f xs) (f x) fun group => x :: group.getD []) key).getD [] = _
    rw [get_update_query, List.filter_cons]
    by_cases h : (f x == key) = true
    · simp [h, get_congr _ h, ih]
    · simp [h, ih]

theorem get_groupBy [EquivBEq κ] [LawfulHashable κ] (f : α → κ) (xs : List α) (key : κ) :
    get (groupBy f xs) key =
      match xs.filter fun x => f x == key with
      | [] => none
      | g :: gs => Option.some (g :: gs) := by
  induction xs with
  | nil => simp [groupBy]
  | cons x xs ih =>
    change get (update (groupBy f xs) (f x) fun group => x :: group.getD []) key = _
    rw [get_update_query, List.filter_cons]
    by_cases h : (f x == key) = true
    · simp only [h, ↓reduceIte]
      rw [get_congr _ h, getD_groupBy]
    · simp [h, ih]

theorem get_groupBy_eq_none_iff [EquivBEq κ] [LawfulHashable κ] (f : α → κ) (xs : List α) (key : κ) :
    get (groupBy f xs) key = none ↔ ∀ x ∈ xs, (f x == key) = false := by
  rw [get_groupBy]
  cases hf : xs.filter (fun x => f x == key) with
  | nil =>
    simpa using List.filter_eq_nil_iff.mp hf
  | cons g gs =>
    simp only [reduceCtorEq, false_iff]
    intro hall
    have hmem : g ∈ xs.filter (fun x => f x == key) := by simp [hf]
    have ⟨hgin, hgkey⟩ := List.mem_filter.mp hmem
    exact Bool.false_ne_true (hall g hgin ▸ hgkey)

end

section
variable {α : Type _} [BEq α] [Hashable α]

private def bump (m : HashMap α Nat) (x : α) : HashMap α Nat :=
  update m x fun old => old.getD 0 + 1

/-- Count occurrences of each element in `xs`; absent keys are omitted rather than mapped to zero. -/
def frequencies (xs : List α) : HashMap α Nat := xs.foldl bump ∅

private theorem getD_foldl_bump [EquivBEq α] [LawfulHashable α] (m : HashMap α Nat) (xs : List α) (key : α) :
    (get (xs.foldl bump m) key).getD 0 =
      (get m key).getD 0 + xs.countP (fun x => x == key) := by
  induction xs generalizing m with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, ih, bump, get_update_query, List.countP_cons]
    by_cases h : (x == key) = true
    · simp [h, get_congr _ h]
      omega
    · simp [h]

theorem getD_frequencies [EquivBEq α] [LawfulHashable α] (xs : List α) (key : α) :
    (get (frequencies xs) key).getD 0 = xs.countP (fun x => x == key) := by
  rw [frequencies, getD_foldl_bump]
  simp

private theorem ne_some_zero_foldl_bump [EquivBEq α] [LawfulHashable α] (m : HashMap α Nat) (xs : List α) (key : α)
    (hm : get m key ≠ Option.some 0) :
    get (xs.foldl bump m) key ≠ Option.some 0 := by
  induction xs generalizing m with
  | nil => exact hm
  | cons x xs ih =>
    apply ih
    rw [bump, get_update_query]
    by_cases h : (x == key) = true
    · simp [h]
    · simp [h, hm]

theorem get_frequencies [EquivBEq α] [LawfulHashable α] (xs : List α) (key : α) :
    get (frequencies xs) key =
      if xs.countP (fun x => x == key) = 0 then none
      else Option.some (xs.countP (fun x => x == key)) := by
  have h0 : get (frequencies xs) key ≠ Option.some 0 :=
    ne_some_zero_foldl_bump ∅ xs key (by simp)
  have hd := getD_frequencies xs key
  cases hg : get (frequencies xs) key with
  | none =>
    simp [hg] at hd
    simp [← hd]
  | some n =>
    simp [hg] at hd h0
    subst hd
    simp [h0]

theorem get_frequencies_eq_none_iff [EquivBEq α] [LawfulHashable α] (xs : List α) (key : α) :
    get (frequencies xs) key = none ↔ ∀ x ∈ xs, (x == key) = false := by
  rw [get_frequencies]
  by_cases hc : xs.countP (fun x => x == key) = 0
  · simp only [hc, ↓reduceIte, true_iff]
    intro x hx
    exact Bool.eq_false_iff.mpr ((List.countP_eq_zero.mp hc) x hx)
  · simp only [hc, ↓reduceIte, reduceCtorEq, false_iff]
    intro hall
    exact hc (List.countP_eq_zero.mpr fun x hx => by simp [hall x hx])

private theorem map_snd_filter_key_toList [EquivBEq α] [LawfulHashable α]
    (m : HashMap α Nat) (key : α) :
    (m.toList.filter fun p => key == p.1).map Prod.snd = (get m key).toList := by
  have value_of_mem (p : α × Nat) (hp : p ∈ m.toList.filter fun p => key == p.1) :
      get m key = Option.some p.2 := by
    have ⟨hmem, hkey⟩ := List.mem_filter.mp hp
    rw [get_congr m hkey]
    exact (HashMap.mem_toList_iff_getKey?_eq_some_and_getElem?_eq_some.mp hmem).2
  have distinct := (HashMap.distinct_keys_toList (m := m)).filter fun p => key == p.1
  cases h : m.toList.filter fun p => key == p.1 with
  | nil =>
    cases hk : m.getKey? key with
    | none =>
      have hv : get m key = none :=
        HashMap.getElem?_eq_none fun hmem => by simp [HashMap.getKey?_eq_some_getKey hmem] at hk
      simp [hv]
    | some stored =>
      have hmem : key ∈ m := HashMap.mem_iff_isSome_getKey?.mpr (by simp [hk])
      have hsk : (stored == key) = true := by
        simpa [hk] using HashMap.getKey?_beq (m := m) (k := key)
      have hpair : (stored, m[key]) ∈ m.toList :=
        HashMap.mem_toList_iff_getKey?_eq_some_and_getElem?_eq_some.mpr
          ⟨by rw [HashMap.getKey?_congr hsk, hk],
            by rw [HashMap.getElem?_congr hsk, HashMap.getElem?_eq_some_getElem hmem]⟩
      have hfiltered : (stored, m[key]) ∈ m.toList.filter fun p => key == p.1 :=
        List.mem_filter.mpr ⟨hpair, BEq.symm (α := α) hsk⟩
      simp [h] at hfiltered
  | cons p ps =>
    rw [h] at distinct
    have hp : p ∈ m.toList.filter fun p => key == p.1 := by simp [h]
    cases ps with
    | nil => simp [value_of_mem p hp]
    | cons q qs =>
      have hq : q ∈ m.toList.filter fun p => key == p.1 := by simp [h]
      have hne := (List.pairwise_cons.mp distinct).1 q (by simp)
      have heq := BEq.trans (BEq.symm (List.mem_filter.mp hp).2) (List.mem_filter.mp hq).2
      simp [heq] at hne

private theorem sum_bump [EquivBEq α] [LawfulHashable α] (m : HashMap α Nat) (key : α) :
    ((bump m key).toList.map Prod.snd).sum = (m.toList.map Prod.snd).sum + 1 := by
  have hi := (((update_equiv_assoc m key fun old => old.getD 0 + 1).toList_perm.trans
    HashMap.toList_insert_perm).map Prod.snd).sum_nat
  have hs := ((List.filter_append_perm (fun (p : α × Nat) => key == p.1) m.toList).map
    Prod.snd).sum_nat
  change ((bump m key).toList.map Prod.snd).sum = _ at hi
  rw [List.map_append, List.sum_append_nat, map_snd_filter_key_toList] at hs
  simp only [List.map_cons, List.sum_cons] at hi
  cases hv : get m key <;> simp [hv] at hi hs <;> omega

private theorem sum_foldl_bump [EquivBEq α] [LawfulHashable α] (m : HashMap α Nat) (xs : List α) :
    ((xs.foldl bump m).toList.map Prod.snd).sum = (m.toList.map Prod.snd).sum + xs.length := by
  induction xs generalizing m with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, ih, sum_bump, List.length_cons]
    omega

theorem sum_frequencies [EquivBEq α] [LawfulHashable α] (xs : List α) :
    ((frequencies xs).toList.map Prod.snd).sum = xs.length := by
  rw [frequencies, sum_foldl_bump]
  simp

end

end Leanclove
