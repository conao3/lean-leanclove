import Leanclove

namespace Leanclove.Test

#guard first ([] : List Nat) == none
#guard first (cons 1 [2, 3]) == Option.some 1
#guard cons 1 [2, 3] == [1, 2, 3]
#guard conj [2, 3] 1 == [1, 2, 3]
#guard rest (conj [2, 3] 1) == [2, 3]
#guard rest ([] : List Nat) == []
#guard next ([] : List Nat) == none
#guard next [1] == none
#guard next [1, 2, 3] == Option.some [2, 3]
#guard concat [1, 2] [3, 4] == [1, 2, 3, 4]
#guard concat ([] : List Nat) [1, 2] == [1, 2]
#guard concat [1, 2] [] == [1, 2]
#guard last [1, 2] == Option.some 2
#guard last [1] == Option.some 1
#guard last ([] : List Nat) == none
#guard butlast [1, 2, 3] == [1, 2]
#guard butlast [1] == []
#guard butlast ([] : List Nat) == []
#guard nth [1, 2] 0 == Option.some 1
#guard nth [1, 2] 1 == Option.some 2
#guard nth [1, 2] 2 == none
#guard nth ([] : List Nat) 0 == none

#guard take 0 [1, 2] == []
#guard drop 0 [1, 2] == [1, 2]
#guard take 5 [1, 2] == [1, 2]
#guard drop 5 [1, 2] == []
#guard take 2 [1, 2, 3] == [1, 2]
#guard drop 2 [1, 2, 3] == [3]
#guard takeWhile (· < 3) [1, 2, 3, 1] == [1, 2]
#guard dropWhile (· < 3) [1, 2, 3, 1] == [3, 1]
#guard takeWhile (· < 3) ([] : List Nat) == []
#guard dropWhile (· < 3) ([] : List Nat) == []
#guard takeWhile (· < 3) [1, 2] == [1, 2]
#guard dropWhile (· < 3) [1, 2] == []
#guard takeWhile (· < 3) [4, 5] == []
#guard dropWhile (· < 3) [4, 5] == [4, 5]
#guard splitAt 2 [1, 2, 3] == ([1, 2], [3])
#guard splitAt 0 [1, 2] == ([], [1, 2])
#guard splitAt 2 [1, 2] == ([1, 2], [])
#guard splitAt 5 [1, 2] == ([1, 2], [])
#guard splitAt 3 ([] : List Nat) == ([], [])
#guard splitWith (· < 3) [1, 2, 3, 1] == ([1, 2], [3, 1])
#guard splitWith (· < 3) [3, 1] == ([], [3, 1])
#guard splitWith (· < 3) [1, 2] == ([1, 2], [])
#guard splitWith (· < 3) ([] : List Nat) == ([], [])
#guard partitionAll 2 [1, 2, 3, 4, 5] == [[1, 2], [3, 4], [5]]
#guard partitionAll 2 [1, 2, 3, 4] == [[1, 2], [3, 4]]
#guard partitionAll 5 [1, 2] == [[1, 2]]
#guard partitionAll 0 [1, 2] == []
#guard partitionAll 2 ([] : List Nat) == []
#guard partition 2 [1, 2, 3, 4, 5] == [[1, 2], [3, 4]]
#guard partition 2 [1, 2, 3, 4] == [[1, 2], [3, 4]]
#guard partition 5 [1, 2] == []
#guard partition 0 [1, 2] == []
#guard partition 2 ([] : List Nat) == []
#guard interleave [1, 2, 3] [4, 5] == [1, 4, 2, 5]
#guard interleave [1] [2, 3, 4] == [1, 2]
#guard interleave ([] : List Nat) [1, 2] == []
#guard interleave [1, 2] ([] : List Nat) == []
#guard interpose 0 [1, 2, 3] == [1, 0, 2, 0, 3]
#guard interpose 0 [1] == [1]
#guard interpose 0 [] == []

#guard distinct [3, 1, 3, 2, 1] == [3, 1, 2]
#guard distinct ([] : List Nat) == []
#guard distinctHash [3, 1, 3, 2, 1] == [3, 1, 2]
#guard distinctHash ([] : List Nat) == []
#guard dedupe [3, 3, 1, 3, 3, 2, 2] == [3, 1, 3, 2]
#guard dedupe ([] : List Nat) == []
#guard (dedupe (range 100000)).length == 100000
#guard distinctHash (range 100000) == range 100000
#guard (partitionAll 1 (range 100000)).length == 100000
#guard (interleave (range 100000) (range 100000)).length == 200000
#guard (iterate 100000 (fun n => n + 1) 0).length == 100000
#guard mapcat (fun n => [n, n + 1]) [1, 3] == [1, 2, 3, 4]
#guard mapcat (fun n => [n, n + 1]) ([] : List Nat) == []
#guard keep (fun n => if n == 2 then none else Option.some false) [1, 2, 3] == [false, false]
#guard keep (fun n : Nat => Option.some n) [] == []
#guard mapIndexed (· + ·) [10, 20, 30] == [10, 21, 32]
#guard mapIndexed (· + ·) ([] : List Nat) == []
#guard keepIndexed (fun i x => if x == 20 then none else Option.some i) [10, 20, 30] == [0, 2]
#guard keepIndexed (fun i (_ : Nat) => Option.some i) [] == []
#guard keepIndexed (fun i x => if i % 2 == 0 then Option.some (i + x) else none) (range 100000) ==
  (range 50000).map (4 * ·)
#guard reductions (· + ·) 10 [1, 2, 3] == [10, 11, 13, 16]
#guard reductions (· + ·) 0 [1, 2, 3] == [0, 1, 3, 6]
#guard reductions (· + ·) 10 ([] : List Nat) == [10]
#guard reductions (fun acc (n : Nat) => acc ++ ":" ++ toString n) "s" [1, 2] == ["s", "s:1", "s:1:2"]
#guard iterate 4 (· * 2) 1 == [1, 2, 4, 8]
#guard iterate 0 (· * 2) 1 == []
#guard Leanclove.repeat 3 "x" == ["x", "x", "x"]
#guard Leanclove.repeat 0 "x" == []
#guard range 4 == [0, 1, 2, 3]
#guard range 0 == []
#guard Leanclove.some (fun n => if n > 1 then Option.some n else none) [1, 2, 3] == Option.some 2
#guard Leanclove.some (fun n => Option.some (n == 1)) [0, 1] == Option.some false
#guard Leanclove.some (fun n : Nat => Option.some n) [] == none
#guard Leanclove.some (fun _ => (none : Option Nat)) [1, 2] == none
#guard every? (· < 3) [0, 2]
#guard !(every? (· < 3) [0, 3, 1])
#guard every? (fun _ => false) ([] : List Nat)
#guard notAny? (· > 3) [1, 2, 3]
#guard !(notAny? (· == 2) [1, 2, 3])
#guard notAny? (fun _ => true) ([] : List Nat)

private def m : Std.HashMap String Nat := zipmap ["a", "b", "a", "unpaired"] [1, 2, 3]
#guard get m "a" == Option.some 3
#guard get m "unpaired" == none
#guard get (zipmap ["a"] [false, true]) "a" == Option.some false
#guard get (zipmap ([] : List String) [1]) "a" == none
#guard get (assoc m "b" 4) "b" == Option.some 4
#guard get (assoc m "b" 4) "a" == Option.some 3
#guard get (dissoc m "a") "a" == none
#guard get (dissoc m "a") "b" == Option.some 2
#guard get (dissoc m "missing") "a" == Option.some 3
#guard get (update m "a" (fun v => v.getD 0 + 1)) "a" == Option.some 4
#guard get (update m "a" (fun v => v.getD 0 + 1)) "b" == Option.some 2
#guard get (update m "c" (fun v => v.getD 0 + 1)) "c" == Option.some 1
#guard get (merge m (zipmap ["a"] [7])) "a" == Option.some 7
#guard get (merge m (zipmap ["a"] [7])) "b" == Option.some 2
#guard get (merge m (zipmap ["onlyRight"] [9])) "onlyRight" == Option.some 9
#guard get (merge m ∅) "a" == Option.some 3
#guard get (merge ∅ m) "a" == Option.some 3
#guard get (selectKeys m ["a", "missing", "a"]) "a" == Option.some 3
#guard get (selectKeys m ["a"]) "b" == none
#guard get (selectKeys m ["missing"]) "missing" == none

private structure SelectionKey where
  id : Nat
  label : String

private instance : BEq SelectionKey where
  beq a b := a.id == b.id

private instance : Hashable SelectionKey where
  hash key := hash key.id

private instance : EquivBEq SelectionKey where
  rfl := by intro a; exact beq_self_eq_true a.id
  symm := by intro a b h; exact BEq.symm (α := Nat) h
  trans := by intro a b c hab hbc; exact BEq.trans (α := Nat) hab hbc

private instance : LawfulHashable SelectionKey where
  hash_eq := by
    intro a b h
    have hid : a.id = b.id := beq_iff_eq.mp h
    change hash a.id = hash b.id
    exact congrArg hash hid

#guard
  let stored : SelectionKey := { id := 1, label := "stored" }
  let original := zipmap [stored] [42]
  let requested : SelectionKey := { id := 1, label := "requested" }
  ((selectKeys original [requested]).getKey? requested).map SelectionKey.label == Option.some "stored"

#guard
  let first : SelectionKey := { id := 1, label := "first" }
  let second : SelectionKey := { id := 1, label := "second" }
  (dedupe [first, second]).map SelectionKey.label == ["first"]

#guard
  let first : SelectionKey := { id := 1, label := "first" }
  let second : SelectionKey := { id := 1, label := "second" }
  (distinct [first, second]).map SelectionKey.label == ["first"]

#guard
  let first : SelectionKey := { id := 1, label := "first" }
  let second : SelectionKey := { id := 1, label := "second" }
  (distinctHash [first, second]).map SelectionKey.label == ["first"]

#guard
  let stored : SelectionKey := { id := 1, label := "stored" }
  let requested : SelectionKey := { id := 1, label := "requested" }
  let updated := update (zipmap [stored] [42]) requested fun old => old.getD 0 + 1
  updated.toList.map (fun (k, v) => (k.label, v)) == [("requested", 43)]

#guard get (groupBy (· % 2) [1, 3, 2, 5, 4]) 1 == Option.some [1, 3, 5]
#guard get (groupBy (· % 2) [1, 3, 2, 5, 4]) 0 == Option.some [2, 4]
#guard get (groupBy (· % 2) [1, 3]) 0 == none
#guard get (groupBy (· % 2) ([] : List Nat)) 0 == none
#guard get (frequencies ["a", "b", "a"]) "a" == Option.some 2
#guard get (frequencies ["a", "b", "a"]) "b" == Option.some 1
#guard get (frequencies ["a", "b", "a"]) "missing" == none
#guard get (frequencies ([] : List String)) "a" == none
#guard ((frequencies ["a", "b", "a"]).toList.map Prod.snd).sum == 3

#guard identity 7 == 7
#guard constantly "fixed" true == "fixed"
#guard comp (· * 3) (· + 1) 2 == 9
#guard comp String.length (fun n : Nat => if n == 0 then "zero" else "nz") 0 == 4
#guard Leanclove.partial Nat.sub 10 3 == 7
#guard complement (· == 1) 2
#guard fnil (· + 1) 10 none == 11
#guard fnil (· + 1) 10 (Option.some 7) == 8
#guard !(fnil id true (Option.some false))
#guard juxt [(· + 1), (· * 3)] 2 == [3, 6]
#guard juxt ([] : List (Nat → Nat)) 2 == []

-- Regression checks for README examples and public theorem signatures / simp reductions.
section TheoremExamples

example (n : Nat) (xs : List Nat) :
    Leanclove.take n xs ++ Leanclove.drop n xs = xs :=
  Leanclove.take_append_drop n xs

example (x : Nat) (xs : List Nat) :
    first (cons x xs) = Option.some x ∧ rest (conj xs x) = xs := by
  simp

example :
    first ([] : List Nat) = none ∧
    rest ([] : List Nat) = [] ∧
    next ([] : List Nat) = none ∧
    next [1] = none ∧
    next [1, 2, 3] = Option.some [2, 3] ∧
    last ([] : List Nat) = none ∧
    butlast ([] : List Nat) = [] ∧
    butlast [1] = [] := by
  simp

example (xs : List Nat) : butlast xs ++ (last xs).toList = xs :=
  butlast_append_last xs

example (x y : Nat) (xs : List Nat) (i : Nat) :
    nth (x :: xs) 0 = Option.some x ∧ nth (x :: y :: xs) (i + 1) = nth (y :: xs) i := by
  simp

example (p : Nat → Bool) (n : Nat) (xs : List Nat) :
    takeWhile p xs ++ dropWhile p xs = xs ∧
    (splitAt n xs).1 ++ (splitAt n xs).2 = xs ∧
    (splitWith p xs).1 ++ (splitWith p xs).2 = xs ∧
    (splitWith p xs).1.all p = true := by
  simp

example (n : Nat) (xs : List Nat) (hn : 0 < n) :
    (partitionAll n xs).flatten = xs ∧
    (partition n xs).length = xs.length / n ∧
    (partition n xs).flatten = take ((xs.length / n) * n) xs :=
  ⟨flatten_partitionAll n xs hn, length_partition n xs hn, flatten_partition n xs⟩

example (n : Nat) (xs : List Nat) (h : n ∣ xs.length) :
    partition n xs = partitionAll n xs :=
  partition_eq_partitionAll_of_dvd h

example (x y sep : Nat) (xs ys : List Nat) :
    interleave ([] : List Nat) ys = [] ∧
    interleave xs ([] : List Nat) = [] ∧
    interleave (x :: xs) (y :: ys) = x :: y :: interleave xs ys ∧
    interpose sep ([] : List Nat) = [] ∧
    interpose sep [x] = [x] ∧
    interpose sep (x :: y :: xs) = x :: sep :: interpose sep (y :: xs) := by
  simp

example (x : Nat) (xs : List Nat) :
    (x ∈ distinct xs ↔ x ∈ xs) ∧
    (distinct xs).Nodup ∧
    (x ∈ dedupe xs ↔ x ∈ xs) ∧
    (List.zipWith (fun a b => !(a == b)) (dedupe xs) (rest (dedupe xs))).all id = true :=
  ⟨mem_distinct, nodup_distinct xs, mem_dedupe, all_zipWith_dedupe_rest xs⟩

example (f : Nat → String → Nat) (init : Nat) (xs : List String) {i : Nat} (hi : i ≤ xs.length) :
    (reductions f init xs)[i]? = Option.some ((take i xs).foldl f init) :=
  getElem?_reductions f init xs hi

example (n i : Nat) (f : Nat → Nat) (seed : Nat) :
    nth (iterate n f seed) i = if i < n then Option.some (Nat.repeat f i seed) else none :=
  nth_iterate n f seed i

example (n i : Nat) (x : String) :
    (Leanclove.repeat n x)[i]? = (if i < n then Option.some x else none) ∧
    (range n)[i]? = (if i < n then Option.some i else none) :=
  ⟨getElem?_repeat n x i, getElem?_range n i⟩

example (mp : Std.HashMap String Nat) (k q : String) (v : Nat) (f : Option Nat → Nat) :
    get (assoc mp k v) k = Option.some v ∧
    get (dissoc mp k) k = none ∧
    get (update mp k f) k = Option.some (f (get mp k)) ∧
    get (update mp k f) q = (if k == q then Option.some (f (get mp k)) else get mp q) := by
  refine ⟨by simp, by simp, by simp, get_update_query mp k q f⟩

example (mp : Std.HashMap SelectionKey Nat) (keys : List SelectionKey) (key : SelectionKey) :
    (selectKeys mp keys).getKey? key = if keys.contains key then mp.getKey? key else none :=
  getKey?_selectKeys mp keys key

example (xs : List SelectionKey) : distinctHash xs = distinct xs :=
  distinctHash_eq_distinct xs

-- Map laws apply to keys whose `BEq` is an equivalence coarser than equality.
example (mp other : Std.HashMap SelectionKey Nat) (k q : SelectionKey) (v : Nat)
    (f : Option Nat → Nat) :
    get (assoc mp k v) q = (if k == q then Option.some v else get mp q) ∧
    get (dissoc mp k) q = (if k == q then none else get mp q) ∧
    get (update mp k f) q = (if k == q then Option.some (f (get mp k)) else get mp q) ∧
    (update mp k f).getKey? q = (if k == q then Option.some k else mp.getKey? q) ∧
    (update mp k f).Equiv (assoc mp k (f (get mp k))) ∧
    get (merge mp other) q = (get other q).or (get mp q) :=
  ⟨get_assoc mp k q v, get_dissoc mp k q, get_update_query mp k q f, getKey?_update mp k q f,
    update_equiv_assoc mp k f, get_merge mp other q⟩

example (mp : Std.HashMap SelectionKey Nat) (keys : List SelectionKey) (key : SelectionKey) :
    get (selectKeys mp keys) key = if keys.contains key then get mp key else none :=
  get_selectKeys mp keys key

example (f : Nat → SelectionKey) (xs : List Nat) (keys : List SelectionKey) (key : SelectionKey) :
    (get (groupBy f xs) key).getD [] = xs.filter (fun x => f x == key) ∧
    (get (frequencies keys) key).getD 0 = keys.countP (fun k => k == key) ∧
    ((frequencies keys).toList.map Prod.snd).sum = keys.length :=
  ⟨getD_groupBy f xs key, getD_frequencies keys key, sum_frequencies keys⟩

example (f : Nat → String) (xs : List Nat) :
    @groupBy Nat String _ _ f xs = groupBy f xs := rfl

example (f : Nat → Nat) (xs : List Nat) (k : Nat) :
    (get (groupBy f xs) k = none ↔ ∀ x ∈ xs, (f x == k) = false) ∧
    (get (frequencies xs) k = none ↔ ∀ x ∈ xs, (x == k) = false) ∧
    ((frequencies xs).toList.map Prod.snd).sum = xs.length :=
  ⟨get_groupBy_eq_none_iff f xs k, get_frequencies_eq_none_iff xs k, sum_frequencies xs⟩

example (f : String → Nat) (g : Bool → String) (p : Nat → Bool) (b : Bool) (n : Nat) :
    identity n = n ∧
    constantly n b = n ∧
    comp f g b = f (g b) ∧
    complement p n = !(p n) ∧
    complement (complement p) = p ∧
    juxt [f, constantly 9] "hi" = [f "hi", 9] := by
  simp

end TheoremExamples

end Leanclove.Test

-- With `Leanclove` opened outside its namespace, `some` still means `Option.some`.
section OpenNamespace

open Leanclove

#guard first [1, 2] == some 1
#guard (match get (frequencies ["a", "a"]) "a" with | some n => n | none => 0) == 2
#guard Leanclove.some (fun n => if n > 1 then some n else none) [1, 2, 3] == some 2

end OpenNamespace

namespace Leanclove.Test

#guard Str.trim "" == ""
#guard Str.trim " \t λ  x\r\n" == "λ  x"
#guard Str.trim " \t\u3000" == ""
#guard Str.trim " \u00a0 x \u00a0 " == "\u00a0 x \u00a0"
#guard Str.trim (String.ofList (List.replicate 100000 ' ') ++ "x y ") == "x y"
#guard Str.blank? ""
#guard Str.blank? (String.ofList (List.replicate 100000 ' '))
#guard Str.blank? "\t\n\r　"
#guard !Str.blank? " x "
#guard !Str.blank? "\u00a0"
#guard Str.split "" "," == [""]
#guard Str.split ",a,,b,," "," == ["", "a", "", "b"]
#guard Str.split ",," "," == []
#guard Str.split "α..β" ".." == ["α", "β"]
#guard Str.split "αβ" "" == ["α", "β"]
#guard Str.join "," [] == ""
#guard Str.join "::" ["a", "", "b"] == "a::::b"
#guard Str.replace "aaaaa" "aa" "b" == "bba"
#guard Str.replace "a.a." "." "$" == "a$a$"
#guard Str.replace "αβ" "" "-" == "-α-β-"
#guard Str.replace "" "" "x" == "x"
#guard Str.upper "az-π" == "AZ-π"
#guard Str.lower "AZ-π" == "az-π"

example (s : String) (h : Str.blank? s) : Str.trim s = "" := Str.trim_of_blank h

section
open Std (HashSet)
open scoped Std.HashSet

private def leftSet := HashSet.ofList [1, 1, 2]
private def rightSet := HashSet.ofList [2, 3]

#guard Set.union leftSet rightSet == HashSet.ofList [3, 2, 1]
#guard Set.intersection leftSet rightSet == HashSet.ofList [2]
#guard Set.difference leftSet rightSet == HashSet.ofList [1]
#guard Set.difference leftSet leftSet == ∅
#guard Set.intersection leftSet ∅ == ∅
#guard Set.union ∅ leftSet == leftSet
#guard Set.subset? ∅ leftSet
#guard Set.subset? leftSet (Set.union leftSet rightSet)
#guard !Set.subset? leftSet rightSet
#guard Set.conj leftSet 2 == leftSet
#guard Set.conj leftSet 3 == Set.union leftSet rightSet
#guard Set.disj leftSet 7 == leftSet
#guard Set.disj leftSet 1 == HashSet.ofList [2]
#guard leftSet.size == 2

example (a b : HashSet Nat) :
    Set.union (Set.difference a b) (Set.intersection a b) ~m a :=
  Set.difference_union_intersection a b

end

private def positives : Transducer Nat Nat :=
  Transducer.comp (Transducer.filter (· > 0))
    (Transducer.comp Transducer.dedupe (Transducer.take 3))

#guard Transducer.into [9] positives [] == [9]
#guard Transducer.into [9] positives [1, 0, 1, 2, 2, 1, 3] == [9, 1, 2, 1]
#guard Transducer.into [] positives [1, 1, 0] == [1]
#guard Transducer.into [] (Transducer.take 0) [1, 2] == []
#guard Transducer.into [] (Transducer.comp (Transducer.take 2) positives) [0, 1, 2] == [1]
#guard Transducer.into [] (Transducer.map String.length) ["α", "ab"] == [1, 2]
#guard Transducer.transduce positives (· + ·) 10 [0, 0] == 10
#guard Transducer.transduce positives (· + ·) 10 [1, 1, 2, 3, 4] == 16
#guard Transducer.transduce Transducer.dedupe (fun n _ => n + 1) 0 (List.range 100000) == 100000

example (xs : List Nat) (f : Nat → String) (p : String → Bool) (n : Nat) :
    Transducer.into [] (Transducer.comp (Transducer.map f)
      (Transducer.comp (Transducer.filter p)
        (Transducer.comp Transducer.dedupe (Transducer.take n)))) xs =
      (dedupe ((xs.map f).filter p)).take n := by
  simp [Transducer.into_eq_append]

end Leanclove.Test
