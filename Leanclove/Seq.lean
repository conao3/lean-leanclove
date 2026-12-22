namespace Leanclove

universe u v
variable {α : Type u} {β : Type v}

def first (xs : List α) : Option α := xs.head?
def rest (xs : List α) : List α := xs.tail

def next (xs : List α) : Option (List α) :=
  match rest xs with
  | [] => none
  | y :: ys => Option.some (y :: ys)

def cons (x : α) (xs : List α) : List α := x :: xs
def conj (xs : List α) (x : α) : List α := cons x xs
def concat (xs ys : List α) : List α := xs ++ ys
def last (xs : List α) : Option α := xs.getLast?
def butlast (xs : List α) : List α := xs.dropLast
def nth (xs : List α) (i : Nat) : Option α := xs[i]?

@[simp] theorem first_cons (x : α) (xs : List α) : first (cons x xs) = Option.some x := rfl
@[simp] theorem rest_cons (x : α) (xs : List α) : rest (cons x xs) = xs := rfl
@[simp] theorem first_conj (xs : List α) (x : α) : first (conj xs x) = Option.some x := rfl

theorem next_eq_none_iff (xs : List α) : next xs = none ↔ xs.length ≤ 1 := by
  rcases xs with _ | ⟨x, _ | ⟨y, ys⟩⟩ <;> simp [next, rest]

theorem concat_assoc (xs ys zs : List α) :
    concat (concat xs ys) zs = concat xs (concat ys zs) :=
  List.append_assoc xs ys zs

theorem last_concat (xs ys : List α) : last (concat xs ys) = (last ys).or (last xs) :=
  List.getLast?_append

@[simp] theorem length_butlast (xs : List α) : (butlast xs).length = xs.length - 1 :=
  List.length_dropLast

theorem nth_eq_none_iff (xs : List α) (i : Nat) : nth xs i = none ↔ xs.length ≤ i :=
  List.getElem?_eq_none_iff

def take (n : Nat) (xs : List α) : List α := xs.take n
def drop (n : Nat) (xs : List α) : List α := xs.drop n
def takeWhile (p : α → Bool) (xs : List α) : List α := xs.takeWhile p
def dropWhile (p : α → Bool) (xs : List α) : List α := xs.dropWhile p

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

theorem flatten_partitionAll (n : Nat) (xs : List α) (hn : 0 < n) :
    (partitionAll n xs).flatten = xs := by
  match n, xs with
  | n + 1, [] => simp [partitionAll]
  | n + 1, x :: xs =>
    rw [partitionAll, List.flatten_cons, flatten_partitionAll (n + 1) (drop (n + 1) (x :: xs)) hn,
      take_append_drop]
termination_by xs.length
decreasing_by simp [drop]; omega

theorem length_of_mem_partition {n : Nat} {xs ys : List α} (h : ys ∈ partition n xs) :
    ys.length = n := by
  exact beq_iff_eq.mp (List.mem_filter.mp h).2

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

@[simp] theorem length_interleave (xs ys : List α) :
    (interleave xs ys).length = 2 * min xs.length ys.length := by
  induction xs generalizing ys with
  | nil => simp [interleave]
  | cons x xs ih =>
    cases ys with
    | nil => simp [interleave]
    | cons y ys => simp [interleave, ih]; omega

def interpose (sep : α) (xs : List α) : List α := xs.intersperse sep

@[simp] theorem length_interpose (sep : α) (xs : List α) :
    (interpose sep xs).length = 2 * xs.length - 1 :=
  List.length_intersperse

def distinct [BEq α] (xs : List α) : List α := xs.eraseDups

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

def mapcat (f : α → List β) (xs : List α) : List β := xs.flatMap f
def keep (f : α → Option β) (xs : List α) : List β := xs.filterMap f
def mapIndexed (f : Nat → α → β) (xs : List α) : List β := xs.mapIdx f
def keepIndexed (f : Nat → α → Option β) (xs : List α) : List β :=
  keep id (mapIndexed f xs)

theorem mapcat_append (f : α → List β) (xs ys : List α) :
    mapcat f (xs ++ ys) = mapcat f xs ++ mapcat f ys := List.flatMap_append

theorem keep_append (f : α → Option β) (xs ys : List α) :
    keep f (xs ++ ys) = keep f xs ++ keep f ys := List.filterMap_append

@[simp] theorem length_mapIndexed (f : Nat → α → β) (xs : List α) :
    (mapIndexed f xs).length = xs.length := List.length_mapIdx

theorem length_keepIndexed_le (f : Nat → α → Option β) (xs : List α) :
    (keepIndexed f xs).length ≤ xs.length := by
  simpa [keepIndexed, keep, mapIndexed] using List.length_filterMap_le id (xs.mapIdx f)

def reductions {β : Type u} {α : Type v} (f : β → α → β) (init : β) (xs : List α) : List β :=
  xs.scanl f init

@[simp] theorem length_reductions {β : Type u} {α : Type v} (f : β → α → β) (init : β) (xs : List α) :
    (reductions f init xs).length = xs.length + 1 := List.length_scanl

@[simp] theorem last_reductions {β : Type u} {α : Type v} (f : β → α → β) (init : β) (xs : List α) :
    last (reductions f init xs) = Option.some (xs.foldl f init) := List.getLast?_scanl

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

def «repeat» (n : Nat) (x : α) : List α := List.replicate n x
def range (n : Nat) : List Nat := List.range n

@[simp] theorem length_iterate (n : Nat) (f : α → α) (seed : α) :
    (iterate n f seed).length = n := by
  induction n generalizing seed with
  | zero => rfl
  | succ n ih => simp [iterate, ih]

@[simp] theorem length_repeat (n : Nat) (x : α) : (Leanclove.«repeat» n x).length = n :=
  List.length_replicate

@[simp] theorem length_range (n : Nat) : (range n).length = n := List.length_range

/-- Return the first result accepted by an Option-valued callback. -/
def some (f : α → Option β) (xs : List α) : Option β := xs.findSome? f
def every? (p : α → Bool) (xs : List α) : Bool := xs.all p
def notAny? (p : α → Bool) (xs : List α) : Bool := !(xs.any p)

theorem some_eq_none_iff (f : α → Option β) (xs : List α) :
    some f xs = none ↔ ∀ x ∈ xs, f x = none := List.findSome?_eq_none_iff

theorem every_eq_true_iff (p : α → Bool) (xs : List α) :
    every? p xs = true ↔ ∀ x ∈ xs, p x = true := List.all_eq_true

theorem notAny_eq_true_iff (p : α → Bool) (xs : List α) :
    notAny? p xs = true ↔ ∀ x ∈ xs, p x = false := by simp [notAny?, List.any_eq_false]

end Leanclove
