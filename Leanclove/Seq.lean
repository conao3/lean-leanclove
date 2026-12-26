import Std.Data.HashSet

namespace Leanclove

universe u v
variable {α : Type u} {β : Type v}

/-- Return the first element of `xs`, or `none` when `xs` is empty. -/
def first (xs : List α) : Option α := xs.head?

/-- Return the elements after the first, or `[]` when `xs` is empty. -/
def rest (xs : List α) : List α := xs.tail

/-- Return the non-empty tail wrapped in `Option.some`, or `none` when fewer than two elements remain. -/
def next (xs : List α) : Option (List α) :=
  match rest xs with
  | [] => none
  | y :: ys => Option.some (y :: ys)

/-- Prepend `x` to `xs`. -/
def cons (x : α) (xs : List α) : List α := x :: xs

/-- Add `x` to the front of `xs`, matching Clojure's list `conj`. -/
def conj (xs : List α) (x : α) : List α := cons x xs

/-- Append two lists `xs` and `ys`. -/
def concat (xs ys : List α) : List α := xs ++ ys

/-- Return the final element of `xs`, or `none` when `xs` is empty. -/
def last (xs : List α) : Option α := xs.getLast?

/-- Return all elements except the last, or `[]` for empty and singleton lists. -/
def butlast (xs : List α) : List α := xs.dropLast

/-- Return the element at zero-based index `i`, or `none` when `i` is out of bounds (no default-value argument). -/
def nth (xs : List α) (i : Nat) : Option α := xs[i]?

theorem first_eq_head? (xs : List α) : first xs = xs.head? := rfl
theorem rest_eq_tail (xs : List α) : rest xs = xs.tail := rfl
theorem cons_eq (x : α) (xs : List α) : cons x xs = x :: xs := rfl
theorem conj_eq_cons (xs : List α) (x : α) : conj xs x = x :: xs := rfl
theorem concat_eq_append (xs ys : List α) : concat xs ys = xs ++ ys := rfl
theorem last_eq_getLast? (xs : List α) : last xs = xs.getLast? := rfl
theorem butlast_eq_dropLast (xs : List α) : butlast xs = xs.dropLast := rfl
theorem nth_eq_getElem? (xs : List α) (i : Nat) : nth xs i = xs[i]? := rfl

@[simp] theorem first_nil : first ([] : List α) = none := rfl
@[simp] theorem first_cons (x : α) (xs : List α) : first (cons x xs) = Option.some x := rfl
@[simp] theorem rest_nil : rest ([] : List α) = [] := rfl
@[simp] theorem rest_cons (x : α) (xs : List α) : rest (cons x xs) = xs := rfl
@[simp] theorem first_conj (xs : List α) (x : α) : first (conj xs x) = Option.some x := rfl
@[simp] theorem rest_conj (xs : List α) (x : α) : rest (conj xs x) = xs := rfl

@[simp] theorem next_nil : next ([] : List α) = none := rfl
@[simp] theorem next_singleton (x : α) : next [x] = none := rfl
@[simp] theorem next_cons_cons (x y : α) (ys : List α) :
    next (x :: y :: ys) = Option.some (y :: ys) := rfl

theorem next_eq_none_iff (xs : List α) : next xs = none ↔ xs.length ≤ 1 := by
  rcases xs with _ | ⟨x, _ | ⟨y, ys⟩⟩ <;> simp [next, rest]

theorem concat_assoc (xs ys zs : List α) :
    concat (concat xs ys) zs = concat xs (concat ys zs) :=
  List.append_assoc xs ys zs

@[simp] theorem last_nil : last ([] : List α) = none := rfl
@[simp] theorem last_singleton (x : α) : last [x] = Option.some x := rfl

theorem last_concat (xs ys : List α) : last (concat xs ys) = (last ys).or (last xs) :=
  List.getLast?_append

@[simp] theorem butlast_nil : butlast ([] : List α) = [] := rfl
@[simp] theorem butlast_singleton (x : α) : butlast [x] = [] := rfl

@[simp] theorem length_butlast (xs : List α) : (butlast xs).length = xs.length - 1 :=
  List.length_dropLast

theorem butlast_append_last (xs : List α) : butlast xs ++ (last xs).toList = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      change x :: butlast (y :: ys) ++ (last (y :: ys)).toList = x :: y :: ys
      simpa [List.cons_append] using congrArg (List.cons x) ih

@[simp] theorem nth_nil (i : Nat) : nth ([] : List α) i = none := rfl
@[simp] theorem nth_cons_zero (x : α) (xs : List α) : nth (x :: xs) 0 = Option.some x := rfl
@[simp] theorem nth_cons_succ (x : α) (xs : List α) (i : Nat) :
    nth (x :: xs) (i + 1) = nth xs i := rfl

theorem nth_eq_none_iff (xs : List α) (i : Nat) : nth xs i = none ↔ xs.length ≤ i :=
  List.getElem?_eq_none_iff

/-- Return at most the first `n` elements of `xs`. -/
def take (n : Nat) (xs : List α) : List α := xs.take n

/-- Drop at most the first `n` elements of `xs` and return the remainder. -/
def drop (n : Nat) (xs : List α) : List α := xs.drop n

/-- Return the longest prefix of `xs` whose elements satisfy `p`. -/
def takeWhile (p : α → Bool) (xs : List α) : List α := xs.takeWhile p

/-- Drop the longest prefix of `xs` satisfying `p` and return the remaining suffix. -/
def dropWhile (p : α → Bool) (xs : List α) : List α := xs.dropWhile p

theorem take_eq_list_take (n : Nat) (xs : List α) : take n xs = xs.take n := rfl
theorem drop_eq_list_drop (n : Nat) (xs : List α) : drop n xs = xs.drop n := rfl
theorem takeWhile_eq_list_takeWhile (p : α → Bool) (xs : List α) :
    takeWhile p xs = xs.takeWhile p := rfl
theorem dropWhile_eq_list_dropWhile (p : α → Bool) (xs : List α) :
    dropWhile p xs = xs.dropWhile p := rfl

@[simp] theorem take_append_drop (n : Nat) (xs : List α) : take n xs ++ drop n xs = xs :=
  List.take_append_drop n xs

@[simp] theorem takeWhile_append_dropWhile (p : α → Bool) (xs : List α) :
    takeWhile p xs ++ dropWhile p xs = xs :=
  List.takeWhile_append_dropWhile

@[simp] theorem length_take (n : Nat) (xs : List α) :
    (take n xs).length = min n xs.length := List.length_take

@[simp] theorem length_drop (n : Nat) (xs : List α) :
    (drop n xs).length = xs.length - n := List.length_drop

/-- Split at index `n`. If the list has fewer than `n` elements, the suffix is empty. -/
def splitAt (n : Nat) (xs : List α) : List α × List α := List.splitAt n xs

/-- Split before the first element that fails the predicate, keeping it in the suffix. -/
def splitWith (p : α → Bool) (xs : List α) : List α × List α := xs.span p

theorem splitAt_eq_list_splitAt (n : Nat) (xs : List α) : splitAt n xs = List.splitAt n xs := rfl
theorem splitWith_eq_span (p : α → Bool) (xs : List α) : splitWith p xs = xs.span p := rfl

theorem splitAt_eq (n : Nat) (xs : List α) :
    splitAt n xs = (take n xs, drop n xs) :=
  List.splitAt_eq

@[simp] theorem splitAt_append (n : Nat) (xs : List α) :
    (splitAt n xs).1 ++ (splitAt n xs).2 = xs := by
  rw [splitAt_eq]
  exact take_append_drop n xs

@[simp] theorem length_splitAt_prefix (n : Nat) (xs : List α) :
    (splitAt n xs).1.length = min n xs.length := by
  rw [splitAt_eq]
  exact length_take n xs

@[simp] theorem length_splitAt_suffix (n : Nat) (xs : List α) :
    (splitAt n xs).2.length = xs.length - n := by
  rw [splitAt_eq]
  exact length_drop n xs

private theorem span_loop_eq (p : α → Bool) (xs acc : List α) :
    List.span.loop p xs acc = (acc.reverse ++ takeWhile p xs, dropWhile p xs) := by
  induction xs generalizing acc with
  | nil => simp [List.span.loop, takeWhile, dropWhile]
  | cons x xs ih =>
    cases h : p x <;>
      simp [List.span.loop, takeWhile, dropWhile, h, ih, List.reverse_cons, List.append_assoc]

theorem splitWith_eq (p : α → Bool) (xs : List α) :
    splitWith p xs = (takeWhile p xs, dropWhile p xs) := by
  simp [splitWith, List.span, span_loop_eq]

@[simp] theorem splitWith_append (p : α → Bool) (xs : List α) :
    (splitWith p xs).1 ++ (splitWith p xs).2 = xs := by
  rw [splitWith_eq]
  exact takeWhile_append_dropWhile p xs

@[simp] theorem all_splitWith_prefix (p : α → Bool) (xs : List α) :
    (splitWith p xs).1.all p = true := by
  rw [splitWith_eq]
  exact List.all_takeWhile

theorem splitWith_suffix_head (p : α → Bool) {xs rest : List α} {x : α}
    (h : (splitWith p xs).2 = x :: rest) : p x = false := by
  rw [splitWith_eq] at h
  change xs.dropWhile p = x :: rest at h
  induction xs with
  | nil => simp at h
  | cons y ys ih =>
    cases hy : p y with
    | false =>
      simp [hy] at h
      simpa [← h.1] using hy
    | true =>
      apply ih
      simpa [List.dropWhile_cons, hy] using h

/-- Non-overlapping chunks, including a short final chunk. A size of zero gives no chunks. -/
def partitionAll (n : Nat) (xs : List α) : List (List α) :=
  match n, xs with
  | 0, _ | _, [] => []
  | n + 1, x :: xs => take (n + 1) (x :: xs) :: partitionAll (n + 1) (drop (n + 1) (x :: xs))
termination_by xs.length
decreasing_by simp [drop]; omega

private def partitionAllGo (step rem : Nat) (xs cur : List α) (acc : List (List α)) :
    List (List α) :=
  match xs with
  | [] =>
    match cur with
    | [] => acc.reverse
    | _ :: _ => (cur.reverse :: acc).reverse
  | x :: xs =>
    match rem with
    | 0 => partitionAllGo step step xs [] ((x :: cur).reverse :: acc)
    | rem + 1 => partitionAllGo step rem xs (x :: cur) acc

private def partitionAllTR (n : Nat) (xs : List α) : List (List α) :=
  match n with
  | 0 => []
  | step + 1 => partitionAllGo step step xs [] []

private theorem partitionAllGo_eq (step rem : Nat) (xs cur : List α) (acc : List (List α))
    (h : cur ≠ [] ∨ xs ≠ []) :
    partitionAllGo step rem xs cur acc =
      acc.reverse ++ (cur.reverse ++ take (rem + 1) xs) ::
        partitionAll (step + 1) (drop (rem + 1) xs) := by
  induction xs generalizing rem cur acc with
  | nil =>
    cases cur with
    | nil => simp at h
    | cons c cs => simp [partitionAllGo, take, drop, partitionAll]
  | cons x xs ih =>
    cases rem with
    | zero =>
      cases xs with
      | nil =>
        simp [partitionAllGo, take, drop, partitionAll, List.reverse_cons]
      | cons y ys =>
        rw [partitionAllGo, ih step [] ((x :: cur).reverse :: acc) (Or.inr (List.cons_ne_nil y ys))]
        simp [take, drop, List.reverse_cons, List.append_assoc]
        rw [partitionAll]
        rfl
    | succ rem =>
      rw [partitionAllGo, ih rem (x :: cur) acc (Or.inl (List.cons_ne_nil x cur))]
      simp [take, drop, List.reverse_cons, List.append_assoc]

@[csimp] private theorem partitionAll_eq_partitionAllTR : @partitionAll = @partitionAllTR := by
  funext α n xs
  cases n with
  | zero => simp [partitionAll, partitionAllTR]
  | succ step =>
    cases xs with
    | nil => simp [partitionAll, partitionAllTR, partitionAllGo]
    | cons x xs =>
      rw [partitionAllTR, partitionAllGo_eq step step (x :: xs) [] [] (Or.inr (List.cons_ne_nil x xs))]
      simp [partitionAll]

/-- Non-overlapping full chunks; discard a short final chunk. -/
def partition (n : Nat) (xs : List α) : List (List α) :=
  (partitionAll n xs).filter fun ys => ys.length == n

@[simp] theorem partitionAll_zero (xs : List α) : partitionAll 0 xs = [] := by
  simp [partitionAll]

@[simp] theorem partitionAll_nil (n : Nat) : partitionAll n ([] : List α) = [] := by
  cases n <;> simp [partitionAll]

theorem flatten_partitionAll (n : Nat) (xs : List α) (hn : 0 < n) :
    (partitionAll n xs).flatten = xs := by
  match n, xs with
  | n + 1, [] => simp
  | n + 1, x :: xs =>
    rw [partitionAll, List.flatten_cons, flatten_partitionAll (n + 1) (drop (n + 1) (x :: xs)) hn,
      take_append_drop]
termination_by xs.length
decreasing_by simp [drop]; omega

theorem length_of_mem_partitionAll {n : Nat} {xs c : List α} (h : c ∈ partitionAll n xs) :
    0 < c.length ∧ c.length ≤ n := by
  match n, xs with
  | 0, _ => simp at h
  | n + 1, [] => simp at h
  | n + 1, x :: xs =>
    rw [partitionAll, List.mem_cons] at h
    rcases h with rfl | h
    · simp [length_take]
      omega
    · exact length_of_mem_partitionAll h
termination_by xs.length
decreasing_by simp [drop]; omega

@[simp] theorem partition_zero (xs : List α) : partition 0 xs = [] := by
  simp [partition]

@[simp] theorem partition_nil (n : Nat) : partition n ([] : List α) = [] := by
  simp [partition]

theorem length_of_mem_partition {n : Nat} {xs ys : List α} (h : ys ∈ partition n xs) :
    ys.length = n := by
  exact beq_iff_eq.mp (List.mem_filter.mp h).2

private theorem partition_step_of_lt (m : Nat) (xs : List α) (h : xs.length < m + 1) :
    partition (m + 1) xs = [] := by
  cases xs with
  | nil => simp [partition]
  | cons x xs =>
    have hdrop : drop (m + 1) (x :: xs) = [] := by
      simp [drop, List.drop_eq_nil_of_le (Nat.le_of_lt h)]
    have htake : ((take (m + 1) (x :: xs)).length == m + 1) = false := by
      rw [beq_eq_false_iff_ne, length_take, List.length_cons]
      simp at h
      omega
    rw [partition, partitionAll, hdrop, partitionAll_nil, List.filter_cons, htake, List.filter_nil]
    rfl

private theorem partition_step_of_le (m : Nat) (xs : List α) (h : m + 1 ≤ xs.length) :
    partition (m + 1) xs = take (m + 1) xs :: partition (m + 1) (drop (m + 1) xs) := by
  cases xs with
  | nil => simp at h
  | cons x xs =>
    have htake : ((take (m + 1) (x :: xs)).length == m + 1) = true := by
      rw [beq_iff_eq, length_take, List.length_cons]
      simp at h
      omega
    rw [partition, partitionAll, List.filter_cons, htake]
    rfl

theorem length_partition (n : Nat) (xs : List α) (hn : 0 < n) :
    (partition n xs).length = xs.length / n := by
  match n with
  | m + 1 =>
    by_cases h : xs.length < m + 1
    · rw [partition_step_of_lt m xs h, Nat.div_eq_of_lt h]
      rfl
    · have hle : m + 1 ≤ xs.length := Nat.le_of_not_lt h
      have hdiv : xs.length / (m + 1) = (xs.length - (m + 1)) / (m + 1) + 1 := by
        rw [Nat.div_eq_ite]
        simp [hle]
      rw [partition_step_of_le m xs hle, List.length_cons,
        length_partition (m + 1) (drop (m + 1) xs) hn, length_drop, hdiv]
termination_by xs.length
decreasing_by simp [drop]; omega

theorem flatten_partition (n : Nat) (xs : List α) :
    (partition n xs).flatten = take ((xs.length / n) * n) xs := by
  match n with
  | 0 => simp [take]
  | m + 1 =>
    by_cases h : xs.length < m + 1
    · rw [partition_step_of_lt m xs h, Nat.div_eq_of_lt h]
      simp [take]
    · have hle : m + 1 ≤ xs.length := Nat.le_of_not_lt h
      have hdiv : (xs.length / (m + 1)) * (m + 1) =
          (m + 1) + ((xs.length - (m + 1)) / (m + 1)) * (m + 1) := by
        rw [Nat.div_eq_ite]
        simp [hle, Nat.add_mul, Nat.add_comm]
      rw [partition_step_of_le m xs hle, List.flatten_cons,
        flatten_partition (m + 1) (drop (m + 1) xs), length_drop, hdiv]
      simp [take, drop, List.take_add]
termination_by xs.length
decreasing_by simp [drop]; omega

theorem partition_eq_partitionAll_of_dvd {n : Nat} {xs : List α} (h : n ∣ xs.length) :
    partition n xs = partitionAll n xs := by
  match n, xs with
  | 0, _ => simp
  | m + 1, [] => simp
  | m + 1, x :: xs =>
    rcases h with ⟨k, hk⟩
    cases k with
    | zero => simp at hk
    | succ k =>
      rw [Nat.mul_succ] at hk
      have hle : m + 1 ≤ (x :: xs).length := by omega
      have hdvd : m + 1 ∣ (drop (m + 1) (x :: xs)).length :=
        ⟨k, by rw [length_drop]; omega⟩
      rw [partition_step_of_le m (x :: xs) hle,
        partition_eq_partitionAll_of_dvd hdvd]
      rw [partitionAll]
termination_by xs.length
decreasing_by simp [drop]; omega

/-- Alternate elements from two lists, stopping when the shorter list ends. -/
def interleave : List α → List α → List α
  | x :: xs, y :: ys => x :: y :: interleave xs ys
  | _, _ => []

private def interleaveGo : List α → List α → List α → List α
  | x :: xs, y :: ys, acc => interleaveGo xs ys (y :: x :: acc)
  | _, _, acc => acc.reverse

private def interleaveTR (xs ys : List α) : List α :=
  interleaveGo xs ys []

private theorem interleaveGo_eq (xs ys acc : List α) :
    interleaveGo xs ys acc = acc.reverse ++ interleave xs ys := by
  induction xs generalizing ys acc with
  | nil => simp [interleaveGo, interleave]
  | cons x xs ih =>
    cases ys with
    | nil => simp [interleaveGo, interleave]
    | cons y ys =>
      simp [interleaveGo, interleave, ih, List.reverse_cons, List.append_assoc]

@[csimp] private theorem interleave_eq_interleaveTR : @interleave = @interleaveTR := by
  funext α xs ys
  simp [interleaveTR, interleaveGo_eq]

@[simp] theorem interleave_nil_left (ys : List α) : interleave [] ys = [] := rfl
@[simp] theorem interleave_nil_right (xs : List α) : interleave xs [] = [] := by
  cases xs <;> rfl
@[simp] theorem interleave_cons_cons (x y : α) (xs ys : List α) :
    interleave (x :: xs) (y :: ys) = x :: y :: interleave xs ys := rfl

@[simp] theorem length_interleave (xs ys : List α) :
    (interleave xs ys).length = 2 * min xs.length ys.length := by
  induction xs generalizing ys with
  | nil => simp [interleave]
  | cons x xs ih =>
    cases ys with
    | nil => simp [interleave]
    | cons y ys => simp [interleave, ih]; omega

/-- Insert `sep` between consecutive elements of `xs`. -/
def interpose (sep : α) (xs : List α) : List α := xs.intersperse sep

theorem interpose_eq_intersperse (sep : α) (xs : List α) :
    interpose sep xs = xs.intersperse sep := rfl

@[simp] theorem interpose_nil (sep : α) : interpose sep [] = [] := rfl
@[simp] theorem interpose_singleton (sep x : α) : interpose sep [x] = [x] := rfl
@[simp] theorem interpose_cons_cons (sep x y : α) (ys : List α) :
    interpose sep (x :: y :: ys) = x :: sep :: interpose sep (y :: ys) := by
  simp [interpose, List.intersperse]

@[simp] theorem length_interpose (sep : α) (xs : List α) :
    (interpose sep xs).length = 2 * xs.length - 1 :=
  List.length_intersperse

/-- Remove duplicates using `BEq` in O(n^2) time, keeping the first occurrence of each value.
Use `distinctHash` for expected linear time when the elements are hashable. -/
def distinct [BEq α] (xs : List α) : List α := xs.eraseDups

theorem distinct_eq_eraseDups [BEq α] (xs : List α) : distinct xs = xs.eraseDups := rfl

@[simp] theorem distinct_nil [BEq α] : distinct ([] : List α) = [] := rfl

@[simp] theorem mem_distinct [BEq α] [LawfulBEq α] {x : α} {xs : List α} :
    x ∈ distinct xs ↔ x ∈ xs := List.mem_eraseDups

theorem nodup_distinct [BEq α] [LawfulBEq α] (xs : List α) : (distinct xs).Nodup := by
  match xs with
  | [] => simp [distinct]
  | x :: xs =>
    change (x :: xs).eraseDups.Nodup
    rw [List.eraseDups_cons, List.nodup_cons]
    refine ⟨?_, nodup_distinct (xs.filter fun y => !(y == x))⟩
    intro h
    have hm : x ∈ distinct (xs.filter fun y => !(y == x)) := h
    simpa using (List.mem_filter.mp (mem_distinct.mp hm)).2
termination_by xs.length
decreasing_by
  exact Nat.lt_succ_of_le (List.length_filter_le _ _)

private def distinctHashGo [BEq α] [Hashable α] :
    List α → Std.HashSet α → List α → List α
  | [], _, acc => acc.reverse
  | x :: xs, seen, acc =>
    if seen.contains x then distinctHashGo xs seen acc
    else distinctHashGo xs (seen.insert x) (x :: acc)

/-- Remove duplicates in expected O(n) time with a `Std.HashSet`, keeping the first occurrence of each value.
Equal to `distinct` when `BEq` is an equivalence and `Hashable` agrees with it (`distinctHash_eq_distinct`);
without those laws the results may differ. -/
def distinctHash [BEq α] [Hashable α] (xs : List α) : List α := distinctHashGo xs ∅ []

@[simp] theorem distinctHash_nil [BEq α] [Hashable α] : distinctHash ([] : List α) = [] := rfl

private theorem distinctHashGo_eq [BEq α] [Hashable α] [EquivBEq α] [LawfulHashable α]
    (xs : List α) (seen : Std.HashSet α) (acc : List α) :
    distinctHashGo xs seen acc =
      acc.reverse ++ (xs.filter fun x => !seen.contains x).eraseDups := by
  induction xs generalizing seen acc with
  | nil => simp [distinctHashGo]
  | cons x xs ih =>
    rw [distinctHashGo]
    by_cases h : seen.contains x = true
    · rw [ite_eq_left h, ih, List.filter_cons]
      simp [h]
    · have hfilter : (xs.filter fun y => !(seen.insert x).contains y) =
          (xs.filter fun y => !seen.contains y).filter fun y => !(y == x) := by
        rw [List.filter_filter]
        congr 1
        funext y
        rw [Std.HashSet.contains_insert, Bool.not_or, BEq.comm (a := x)]
      rw [ite_eq_right h, ih, hfilter, List.filter_cons]
      simp [h, List.eraseDups_cons, List.append_assoc]

theorem distinctHash_eq_distinct [BEq α] [Hashable α] [EquivBEq α] [LawfulHashable α]
    (xs : List α) : distinctHash xs = distinct xs := by
  have hfilter : (xs.filter fun x => !(∅ : Std.HashSet α).contains x) = xs := by simp
  rw [distinctHash, distinctHashGo_eq, hfilter]
  rfl

private def dedupeAfter [BEq α] (prev : α) : List α → List α
  | [] => []
  | x :: xs => if prev == x then dedupeAfter prev xs else x :: dedupeAfter x xs

/-- Retain only the first element of each run of equal values. -/
def dedupe [BEq α] : List α → List α
  | [] => []
  | x :: xs => x :: dedupeAfter x xs

private theorem eraseRepsBy_loop_eq [BEq α] (prev : α) (xs acc : List α) :
    List.eraseRepsBy.loop (· == ·) prev xs acc =
      acc.reverse ++ prev :: dedupeAfter prev xs := by
  induction xs generalizing prev acc with
  | nil => simp [List.eraseRepsBy.loop, dedupeAfter]
  | cons x xs ih =>
    cases h : prev == x <;>
      simp [List.eraseRepsBy.loop, dedupeAfter, h, ih, List.reverse_cons, List.append_assoc]

-- Use the standard library's tail-recursive loop at runtime without changing the proof API.
@[csimp] private theorem dedupe_eq_eraseReps : @dedupe = @List.eraseReps := by
  funext α _ xs
  cases xs <;> simp [dedupe, List.eraseReps, List.eraseRepsBy, eraseRepsBy_loop_eq]

@[simp] theorem dedupe_nil [BEq α] : dedupe ([] : List α) = [] := rfl
@[simp] theorem dedupe_singleton [BEq α] (x : α) : dedupe [x] = [x] := rfl

theorem dedupe_eq_nil_iff [BEq α] (xs : List α) : dedupe xs = [] ↔ xs = [] := by
  cases xs <;> simp [dedupe]

theorem dedupe_cons_cons [BEq α] (x y : α) (xs : List α) :
    dedupe (x :: y :: xs) = if x == y then dedupe (x :: xs) else x :: dedupe (y :: xs) := by
  cases h : x == y <;> simp [dedupe, dedupeAfter, h]

private theorem mem_cons_dedupeAfter [BEq α] [LawfulBEq α] (prev x : α) (xs : List α) :
    x ∈ prev :: dedupeAfter prev xs ↔ x ∈ prev :: xs := by
  induction xs generalizing prev with
  | nil => rfl
  | cons y ys ih =>
    by_cases h : (prev == y) = true
    · have he := beq_iff_eq.mp h
      subst he
      simpa [dedupeAfter] using ih prev
    · simp only [dedupeAfter, h, Bool.false_eq_true, ↓reduceIte]
      rw [List.mem_cons, ih y, ← List.mem_cons]

@[simp] theorem mem_dedupe [BEq α] [LawfulBEq α] {x : α} {xs : List α} :
    x ∈ dedupe xs ↔ x ∈ xs := by
  cases xs with
  | nil => rfl
  | cons y ys => exact mem_cons_dedupeAfter y x ys

private theorem dedupeAfter_getElem?_succ_beq_false [BEq α] (prev : α) (xs : List α) (i : Nat)
    {a b : α}
    (ha : (prev :: dedupeAfter prev xs)[i]? = Option.some a)
    (hb : (prev :: dedupeAfter prev xs)[i + 1]? = Option.some b) :
    (a == b) = false := by
  induction xs generalizing prev i with
  | nil =>
    cases i <;> simp [dedupeAfter] at hb
  | cons x xs ih =>
    by_cases h : (prev == x) = true
    · simp only [dedupeAfter, h, ↓reduceIte] at ha hb
      exact ih prev i ha hb
    · simp only [dedupeAfter, h, Bool.false_eq_true, ↓reduceIte] at ha hb
      cases i with
      | zero =>
        simp at ha hb
        subst ha hb
        exact Bool.eq_false_iff.mpr h
      | succ i =>
        exact ih x i ha hb

theorem dedupe_getElem?_succ_beq_false [BEq α] (xs : List α) (i : Nat) {a b : α}
    (ha : (dedupe xs)[i]? = Option.some a)
    (hb : (dedupe xs)[i + 1]? = Option.some b) :
    (a == b) = false := by
  cases xs with
  | nil => simp at ha
  | cons x xs => exact dedupeAfter_getElem?_succ_beq_false x xs i ha hb

private theorem all_zipWith_dedupeAfter [BEq α] (prev : α) (xs : List α) :
    (List.zipWith (fun a b => !(a == b)) (prev :: dedupeAfter prev xs) (dedupeAfter prev xs)).all id =
      true := by
  induction xs generalizing prev with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : (prev == x) = true
    · simpa [dedupeAfter, h] using ih prev
    · have hnot : (!(prev == x)) = true := by simp [Bool.eq_false_iff.mpr h]
      simpa [dedupeAfter, h, hnot] using ih x

theorem all_zipWith_dedupe_rest [BEq α] (xs : List α) :
    (List.zipWith (fun a b => !(a == b)) (dedupe xs) (rest (dedupe xs))).all id = true := by
  cases xs with
  | nil => rfl
  | cons x xs => exact all_zipWith_dedupeAfter x xs

private theorem dedupeAfter_sublist [BEq α] (prev : α) (xs : List α) :
    List.Sublist (dedupeAfter prev xs) xs := by
  induction xs generalizing prev with
  | nil => exact .slnil
  | cons x xs ih =>
    by_cases h : (prev == x) = true
    · simpa [dedupeAfter, h] using (ih prev).cons x
    · simpa [dedupeAfter, h] using (ih x).cons_cons x

theorem dedupe_sublist [BEq α] (xs : List α) : List.Sublist (dedupe xs) xs := by
  cases xs with
  | nil => exact .slnil
  | cons x xs => exact (dedupeAfter_sublist x xs).cons_cons x

theorem dedupe_cons_self [BEq α] [LawfulBEq α] (x : α) (xs : List α) :
    dedupe (x :: x :: xs) = dedupe (x :: xs) := by simp [dedupe, dedupeAfter]

/-- Map `f` over `xs` and concatenate the resulting lists in order. -/
def mapcat (f : α → List β) (xs : List α) : List β := xs.flatMap f

/-- Collect results where `f` returns `Option.some y`, keeping `Option.some false` as a present value. -/
def keep (f : α → Option β) (xs : List α) : List β := xs.filterMap f

/-- Apply `f` to each zero-based index and element of `xs`. -/
def mapIndexed (f : Nat → α → β) (xs : List α) : List β := xs.mapIdx f

/-- Collect results where `f index element` returns `Option.some y`, keeping `Option.some false` as a present value. -/
def keepIndexed (f : Nat → α → Option β) (xs : List α) : List β :=
  keep id (mapIndexed f xs)

private def keepIndexedGo (f : Nat → α → Option β) : List α → Nat → List β → List β
  | [], _, acc => acc.reverse
  | x :: xs, i, acc =>
    match f i x with
    | none => keepIndexedGo f xs (i + 1) acc
    | Option.some y => keepIndexedGo f xs (i + 1) (y :: acc)

private def keepIndexedTR (f : Nat → α → Option β) (xs : List α) : List β :=
  keepIndexedGo f xs 0 []

private theorem keepIndexedGo_eq (f : Nat → α → Option β) (xs : List α) (i : Nat) (acc : List β) :
    keepIndexedGo f xs i acc =
      acc.reverse ++ (xs.mapIdx fun j x => f (j + i) x).filterMap id := by
  induction xs generalizing i acc with
  | nil => simp [keepIndexedGo]
  | cons x xs ih =>
    cases h : f i x <;>
      simp [keepIndexedGo, h, ih, List.mapIdx_cons, Nat.add_assoc, Nat.add_comm 1]

-- Build the result in one pass at runtime instead of filtering an intermediate mapped list.
@[csimp] private theorem keepIndexed_eq_keepIndexedTR : @keepIndexed = @keepIndexedTR := by
  funext α β f xs
  simp [keepIndexed, keep, mapIndexed, keepIndexedTR, keepIndexedGo_eq]

theorem mapcat_eq_flatMap (f : α → List β) (xs : List α) : mapcat f xs = xs.flatMap f := rfl
theorem keep_eq_filterMap (f : α → Option β) (xs : List α) : keep f xs = xs.filterMap f := rfl
theorem mapIndexed_eq_mapIdx (f : Nat → α → β) (xs : List α) :
    mapIndexed f xs = xs.mapIdx f := rfl
theorem keepIndexed_eq_filterMap_mapIdx (f : Nat → α → Option β) (xs : List α) :
    keepIndexed f xs = (xs.mapIdx f).filterMap id := rfl

@[simp] theorem mapcat_nil (f : α → List β) : mapcat f [] = [] := rfl
@[simp] theorem mapcat_cons (f : α → List β) (x : α) (xs : List α) :
    mapcat f (x :: xs) = f x ++ mapcat f xs := List.flatMap_cons

theorem mapcat_append (f : α → List β) (xs ys : List α) :
    mapcat f (xs ++ ys) = mapcat f xs ++ mapcat f ys := List.flatMap_append

@[simp] theorem keep_nil (f : α → Option β) : keep f [] = [] := rfl
@[simp] theorem keep_cons (f : α → Option β) (x : α) (xs : List α) :
    keep f (x :: xs) =
      match f x with
      | none => keep f xs
      | Option.some y => y :: keep f xs := List.filterMap_cons

theorem keep_append (f : α → Option β) (xs ys : List α) :
    keep f (xs ++ ys) = keep f xs ++ keep f ys := List.filterMap_append

@[simp] theorem length_mapIndexed (f : Nat → α → β) (xs : List α) :
    (mapIndexed f xs).length = xs.length := List.length_mapIdx

@[simp] theorem getElem?_mapIndexed (f : Nat → α → β) (xs : List α) (i : Nat) :
    (mapIndexed f xs)[i]? = (xs[i]?).map (f i) := List.getElem?_mapIdx

theorem length_keepIndexed_le (f : Nat → α → Option β) (xs : List α) :
    (keepIndexed f xs).length ≤ xs.length := by
  simpa [keepIndexed, keep, mapIndexed] using List.length_filterMap_le id (xs.mapIdx f)

/-- Return all intermediate accumulator states of a left fold starting from `init`. -/
def reductions {β : Type u} {α : Type v} (f : β → α → β) (init : β) (xs : List α) : List β :=
  xs.scanl f init

theorem reductions_eq_scanl {β : Type u} {α : Type v} (f : β → α → β) (init : β) (xs : List α) :
    reductions f init xs = xs.scanl f init := rfl

@[simp] theorem length_reductions {β : Type u} {α : Type v}
    (f : β → α → β) (init : β) (xs : List α) :
    (reductions f init xs).length = xs.length + 1 := List.length_scanl

@[simp] theorem last_reductions {β : Type u} {α : Type v}
    (f : β → α → β) (init : β) (xs : List α) :
    last (reductions f init xs) = Option.some (xs.foldl f init) := List.getLast?_scanl

theorem getElem?_reductions {β : Type u} {α : Type v}
    (f : β → α → β) (init : β) (xs : List α) {i : Nat} (hi : i ≤ xs.length) :
    (reductions f init xs)[i]? = Option.some ((take i xs).foldl f init) := by
  induction xs generalizing init i with
  | nil =>
    have hi0 : i = 0 := Nat.eq_zero_of_le_zero hi
    subst hi0
    rfl
  | cons x xs ih =>
    rw [reductions, List.scanl_cons]
    cases i with
    | zero => rfl
    | succ i =>
      have hi' : i ≤ xs.length := Nat.le_of_succ_le_succ hi
      simpa [reductions, take] using ih (f init x) hi'

/-- The first `n` terms of repeated application, starting with the seed. -/
def iterate : Nat → (α → α) → α → List α
  | 0, _, _ => []
  | n + 1, f, seed => seed :: iterate n f (f seed)

private def iterateGo : Nat → (α → α) → α → List α → List α
  | 0, _, _, acc => acc.reverse
  | n + 1, f, seed, acc => iterateGo n f (f seed) (seed :: acc)

private def iterateTR (n : Nat) (f : α → α) (seed : α) : List α :=
  iterateGo n f seed []

private theorem iterateGo_eq (n : Nat) (f : α → α) (seed : α) (acc : List α) :
    iterateGo n f seed acc = acc.reverse ++ iterate n f seed := by
  induction n generalizing seed acc with
  | zero => simp [iterateGo, iterate]
  | succ n ih =>
    simp [iterateGo, iterate, ih, List.reverse_cons, List.append_assoc]

@[csimp] private theorem iterate_eq_iterateTR : @iterate = @iterateTR := by
  funext α n f seed
  simp [iterateTR, iterateGo_eq]

/-- Build a list containing `n` copies of `x`. -/
def «repeat» (n : Nat) (x : α) : List α := List.replicate n x

/-- Return `[0, 1, ..., n - 1]`, or `[]` when `n` is zero. -/
def range (n : Nat) : List Nat := List.range n

theorem repeat_eq_replicate (n : Nat) (x : α) :
    Leanclove.«repeat» n x = List.replicate n x := rfl
theorem range_eq_list_range (n : Nat) : range n = List.range n := rfl

@[simp] theorem iterate_zero (f : α → α) (seed : α) : iterate 0 f seed = [] := rfl
@[simp] theorem iterate_succ (n : Nat) (f : α → α) (seed : α) :
    iterate (n + 1) f seed = seed :: iterate n f (f seed) := rfl

@[simp] theorem length_iterate (n : Nat) (f : α → α) (seed : α) :
    (iterate n f seed).length = n := by
  induction n generalizing seed with
  | zero => rfl
  | succ n ih => simp [iterate, ih]

private theorem nat_repeat_apply (f : α → α) (i : Nat) (seed : α) :
    Nat.repeat f i (f seed) = Nat.repeat f (i + 1) seed := by
  induction i with
  | zero => rfl
  | succ i ih =>
    change f (Nat.repeat f i (f seed)) = f (Nat.repeat f (i + 1) seed)
    rw [ih]

theorem nth_iterate (n : Nat) (f : α → α) (seed : α) (i : Nat) :
    nth (iterate n f seed) i =
      if i < n then Option.some (Nat.repeat f i seed) else none := by
  induction n generalizing seed i with
  | zero => simp [iterate]
  | succ n ih =>
    cases i with
    | zero => simp [iterate, Nat.repeat]
    | succ i =>
      rw [iterate, nth_cons_succ, ih (f seed) i, nat_repeat_apply]
      by_cases h : i < n
      · have h1 : i + 1 < n + 1 := Nat.succ_lt_succ h
        simp [h, h1]
      · have h1 : ¬ (i + 1 < n + 1) := by omega
        simp [h, h1]

@[simp] theorem length_repeat (n : Nat) (x : α) : (Leanclove.«repeat» n x).length = n :=
  List.length_replicate

@[simp] theorem mem_repeat {n : Nat} {x y : α} :
    y ∈ Leanclove.«repeat» n x ↔ n ≠ 0 ∧ y = x :=
  List.mem_replicate

theorem getElem?_repeat (n : Nat) (x : α) (i : Nat) :
    (Leanclove.«repeat» n x)[i]? = if i < n then Option.some x else none :=
  List.getElem?_replicate

@[simp] theorem length_range (n : Nat) : (range n).length = n := List.length_range

theorem getElem?_range (n i : Nat) :
    (range n)[i]? = if i < n then Option.some i else none := by
  by_cases h : i < n
  · simp [range, h]
  · have hnone : (range n)[i]? = none := by
      rw [List.getElem?_eq_none_iff, length_range]
      omega
    rw [hnone]
    simp [h]

/-- Return the first `Option.some y` produced by `f` on `xs`, keeping `Option.some false` as a present value.
Protected, so `some` still means `Option.some` after `open Leanclove`; call it as `Leanclove.some`. -/
protected def some (f : α → Option β) (xs : List α) : Option β := xs.findSome? f

/-- Return `true` when `p` holds for every element of `xs` (vacuously `true` on `[]`). -/
def every? (p : α → Bool) (xs : List α) : Bool := xs.all p

/-- Return `true` when `p` returns `false` for every element of `xs`. -/
def notAny? (p : α → Bool) (xs : List α) : Bool := !(xs.any p)

theorem some_eq_findSome? (f : α → Option β) (xs : List α) : Leanclove.some f xs = xs.findSome? f := rfl
theorem every?_eq_all (p : α → Bool) (xs : List α) : every? p xs = xs.all p := rfl
theorem notAny?_eq_not_any (p : α → Bool) (xs : List α) : notAny? p xs = !(xs.any p) := rfl

@[simp] theorem some_nil (f : α → Option β) : Leanclove.some f [] = none := rfl
@[simp] theorem some_cons (f : α → Option β) (x : α) (xs : List α) :
    Leanclove.some f (x :: xs) = (f x).or (Leanclove.some f xs) := by
  simp [Leanclove.some, List.findSome?_cons]
  cases f x <;> rfl

theorem some_eq_none_iff (f : α → Option β) (xs : List α) :
    Leanclove.some f xs = none ↔ ∀ x ∈ xs, f x = none := List.findSome?_eq_none_iff

theorem every_eq_true_iff (p : α → Bool) (xs : List α) :
    every? p xs = true ↔ ∀ x ∈ xs, p x = true := List.all_eq_true

theorem notAny_eq_true_iff (p : α → Bool) (xs : List α) :
    notAny? p xs = true ↔ ∀ x ∈ xs, p x = false := by simp [notAny?, List.any_eq_false]

end Leanclove
