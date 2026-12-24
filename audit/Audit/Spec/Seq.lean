import Leanclove.Seq

/-!
`Int` instances of the public functions of `Leanclove.Seq`, with the library laws that `#assay` checks
against wrong replacements of each instance. Every law is proved by the library theorem it instantiates.
-/

namespace Audit

def first (xs : List Int) : Option Int := Leanclove.first xs
theorem first_cons (x : Int) (xs : List Int) : first (x :: xs) = some x := Leanclove.first_cons x xs

def rest (xs : List Int) : List Int := Leanclove.rest xs
theorem rest_cons (x : Int) (xs : List Int) : rest (x :: xs) = xs := Leanclove.rest_cons x xs

def next (xs : List Int) : Option (List Int) := Leanclove.next xs
theorem next_cons_cons (x y : Int) (ys : List Int) : next (x :: y :: ys) = some (y :: ys) :=
  Leanclove.next_cons_cons x y ys
theorem next_eq_none_iff (xs : List Int) : next xs = none ↔ xs.length ≤ 1 :=
  Leanclove.next_eq_none_iff xs

def cons (x : Int) (xs : List Int) : List Int := Leanclove.cons x xs
theorem cons_eq (x : Int) (xs : List Int) : cons x xs = x :: xs := Leanclove.cons_eq x xs

def conj (xs : List Int) (x : Int) : List Int := Leanclove.conj xs x
theorem conj_eq_cons (xs : List Int) (x : Int) : conj xs x = x :: xs := Leanclove.conj_eq_cons xs x

def concat (xs ys : List Int) : List Int := Leanclove.concat xs ys
theorem concat_eq_append (xs ys : List Int) : concat xs ys = xs ++ ys :=
  Leanclove.concat_eq_append xs ys

def last (xs : List Int) : Option Int := Leanclove.last xs
def butlast (xs : List Int) : List Int := Leanclove.butlast xs
theorem last_singleton (x : Int) : last [x] = some x := Leanclove.last_singleton x
theorem length_butlast (xs : List Int) : (butlast xs).length = xs.length - 1 :=
  Leanclove.length_butlast xs
theorem butlast_append_last (xs : List Int) : butlast xs ++ (last xs).toList = xs :=
  Leanclove.butlast_append_last xs

def nth (xs : List Int) (i : Nat) : Option Int := Leanclove.nth xs i
theorem nth_cons_zero (x : Int) (xs : List Int) : nth (x :: xs) 0 = some x :=
  Leanclove.nth_cons_zero x xs
theorem nth_eq_none_iff (xs : List Int) (i : Nat) : nth xs i = none ↔ xs.length ≤ i :=
  Leanclove.nth_eq_none_iff xs i

def take (n : Nat) (xs : List Int) : List Int := Leanclove.take n xs
def drop (n : Nat) (xs : List Int) : List Int := Leanclove.drop n xs
theorem take_append_drop (n : Nat) (xs : List Int) : take n xs ++ drop n xs = xs :=
  Leanclove.take_append_drop n xs
theorem length_take (n : Nat) (xs : List Int) : (take n xs).length = min n xs.length :=
  Leanclove.length_take n xs
theorem length_drop (n : Nat) (xs : List Int) : (drop n xs).length = xs.length - n :=
  Leanclove.length_drop n xs

def takeWhile (p : Int → Bool) (xs : List Int) : List Int := Leanclove.takeWhile p xs
def dropWhile (p : Int → Bool) (xs : List Int) : List Int := Leanclove.dropWhile p xs
theorem takeWhile_append_dropWhile (p : Int → Bool) (xs : List Int) :
    takeWhile p xs ++ dropWhile p xs = xs :=
  Leanclove.takeWhile_append_dropWhile p xs

def splitAtPrefix (n : Nat) (xs : List Int) : List Int := (Leanclove.splitAt n xs).1
def splitAtSuffix (n : Nat) (xs : List Int) : List Int := (Leanclove.splitAt n xs).2
theorem splitAt_append (n : Nat) (xs : List Int) : splitAtPrefix n xs ++ splitAtSuffix n xs = xs :=
  Leanclove.splitAt_append n xs
theorem length_splitAt_prefix (n : Nat) (xs : List Int) :
    (splitAtPrefix n xs).length = min n xs.length :=
  Leanclove.length_splitAt_prefix n xs
theorem length_splitAt_suffix (n : Nat) (xs : List Int) :
    (splitAtSuffix n xs).length = xs.length - n :=
  Leanclove.length_splitAt_suffix n xs

def splitWithPrefix (p : Int → Bool) (xs : List Int) : List Int := (Leanclove.splitWith p xs).1
def splitWithSuffix (p : Int → Bool) (xs : List Int) : List Int := (Leanclove.splitWith p xs).2
theorem splitWith_append (p : Int → Bool) (xs : List Int) :
    splitWithPrefix p xs ++ splitWithSuffix p xs = xs :=
  Leanclove.splitWith_append p xs
theorem all_splitWith_prefix (p : Int → Bool) (xs : List Int) :
    (splitWithPrefix p xs).all p = true :=
  Leanclove.all_splitWith_prefix p xs
theorem splitWith_suffix_head (p : Int → Bool) (xs : List Int) :
    (splitWithSuffix p xs).head?.all (fun x => !p x) = true := by
  cases h : splitWithSuffix p xs with
  | nil => rfl
  | cons x rest => simp [Leanclove.splitWith_suffix_head p h]

def partitionAll (n : Nat) (xs : List Int) : List (List Int) := Leanclove.partitionAll n xs
theorem flatten_partitionAll (n : Nat) (xs : List Int) (hn : 0 < n) :
    (partitionAll n xs).flatten = xs :=
  Leanclove.flatten_partitionAll n xs hn

def partition (n : Nat) (xs : List Int) : List (List Int) := Leanclove.partition n xs
theorem length_partition (n : Nat) (xs : List Int) (hn : 0 < n) :
    (partition n xs).length = xs.length / n :=
  Leanclove.length_partition n xs hn
theorem flatten_partition (n : Nat) (xs : List Int) :
    (partition n xs).flatten = xs.take ((xs.length / n) * n) :=
  Leanclove.flatten_partition n xs

def interleave (xs ys : List Int) : List Int := Leanclove.interleave xs ys
theorem interleave_cons_cons (x y : Int) (xs ys : List Int) :
    interleave (x :: xs) (y :: ys) = x :: y :: interleave xs ys :=
  Leanclove.interleave_cons_cons x y xs ys
theorem length_interleave (xs ys : List Int) :
    (interleave xs ys).length = 2 * min xs.length ys.length :=
  Leanclove.length_interleave xs ys

def interpose (sep : Int) (xs : List Int) : List Int := Leanclove.interpose sep xs
theorem interpose_cons_cons (sep x y : Int) (ys : List Int) :
    interpose sep (x :: y :: ys) = x :: sep :: interpose sep (y :: ys) :=
  Leanclove.interpose_cons_cons sep x y ys
theorem length_interpose (sep : Int) (xs : List Int) :
    (interpose sep xs).length = 2 * xs.length - 1 :=
  Leanclove.length_interpose sep xs

def distinct (xs : List Int) : List Int := Leanclove.distinct xs
theorem mem_distinct (x : Int) (xs : List Int) : x ∈ distinct xs ↔ x ∈ xs := Leanclove.mem_distinct
theorem nodup_distinct (xs : List Int) : (distinct xs).Nodup := Leanclove.nodup_distinct xs

def distinctHash (xs : List Int) : List Int := Leanclove.distinctHash xs
theorem distinctHash_eq_distinct (xs : List Int) : distinctHash xs = Leanclove.distinct xs :=
  Leanclove.distinctHash_eq_distinct xs

def dedupe (xs : List Int) : List Int := Leanclove.dedupe xs
theorem mem_dedupe (x : Int) (xs : List Int) : x ∈ dedupe xs ↔ x ∈ xs := Leanclove.mem_dedupe
theorem all_zipWith_dedupe_rest (xs : List Int) :
    (List.zipWith (fun a b => !(a == b)) (dedupe xs) (dedupe xs).tail).all id = true :=
  Leanclove.all_zipWith_dedupe_rest xs
theorem dedupe_sublist (xs : List Int) : List.Sublist (dedupe xs) xs := Leanclove.dedupe_sublist xs

def mapcat (f : Int → List Int) (xs : List Int) : List Int := Leanclove.mapcat f xs
theorem mapcat_cons (f : Int → List Int) (x : Int) (xs : List Int) :
    mapcat f (x :: xs) = f x ++ mapcat f xs :=
  Leanclove.mapcat_cons f x xs

def keep (f : Int → Option Int) (xs : List Int) : List Int := Leanclove.keep f xs
theorem keep_cons (f : Int → Option Int) (x : Int) (xs : List Int) :
    keep f (x :: xs) = (f x).toList ++ keep f xs := by
  unfold keep
  rw [Leanclove.keep_cons]
  cases f x <;> rfl

def mapIndexed (f : Nat → Int → Int) (xs : List Int) : List Int := Leanclove.mapIndexed f xs
theorem getElem?_mapIndexed (f : Nat → Int → Int) (xs : List Int) (i : Nat) :
    (mapIndexed f xs)[i]? = (xs[i]?).map (f i) :=
  Leanclove.getElem?_mapIndexed f xs i

def keepIndexed (f : Nat → Int → Option Int) (xs : List Int) : List Int := Leanclove.keepIndexed f xs
theorem keepIndexed_eq_filterMap_mapIdx (f : Nat → Int → Option Int) (xs : List Int) :
    keepIndexed f xs = (xs.mapIdx f).filterMap id :=
  Leanclove.keepIndexed_eq_filterMap_mapIdx f xs

def reductions (f : Int → Int → Int) (init : Int) (xs : List Int) : List Int :=
  Leanclove.reductions f init xs
theorem length_reductions (f : Int → Int → Int) (init : Int) (xs : List Int) :
    (reductions f init xs).length = xs.length + 1 :=
  Leanclove.length_reductions f init xs
theorem last_reductions (f : Int → Int → Int) (init : Int) (xs : List Int) :
    (reductions f init xs).getLast? = some (xs.foldl f init) :=
  Leanclove.last_reductions f init xs

def iterate (n : Nat) (f : Int → Int) (seed : Int) : List Int := Leanclove.iterate n f seed
theorem nth_iterate (n : Nat) (f : Int → Int) (seed : Int) (i : Nat) :
    (iterate n f seed)[i]? = if i < n then some (Nat.repeat f i seed) else none :=
  Leanclove.nth_iterate n f seed i

def repeated (n : Nat) (x : Int) : List Int := Leanclove.repeat n x
theorem getElem?_repeat (n : Nat) (x : Int) (i : Nat) :
    (repeated n x)[i]? = if i < n then some x else none :=
  Leanclove.getElem?_repeat n x i

def range (n : Nat) : List Nat := Leanclove.range n
theorem getElem?_range (n i : Nat) : (range n)[i]? = if i < n then some i else none :=
  Leanclove.getElem?_range n i

def firstSome (f : Int → Option Int) (xs : List Int) : Option Int := Leanclove.some f xs
theorem some_cons (f : Int → Option Int) (x : Int) (xs : List Int) :
    firstSome f (x :: xs) = (f x).or (firstSome f xs) :=
  Leanclove.some_cons f x xs

def every? (p : Int → Bool) (xs : List Int) : Bool := Leanclove.every? p xs
theorem every_eq_true_iff (p : Int → Bool) (xs : List Int) :
    every? p xs = true ↔ ∀ x ∈ xs, p x = true :=
  Leanclove.every_eq_true_iff p xs

def notAny? (p : Int → Bool) (xs : List Int) : Bool := Leanclove.notAny? p xs
theorem notAny_eq_true_iff (p : Int → Bool) (xs : List Int) :
    notAny? p xs = true ↔ ∀ x ∈ xs, p x = false :=
  Leanclove.notAny_eq_true_iff p xs

end Audit
