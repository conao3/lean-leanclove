namespace Leanclove.Str

/-- Java Character.isWhitespace, excluding non-breaking spaces. -/
def whitespace (c : Char) : Bool :=
  let n := c.toNat
  (9 ≤ n && n ≤ 13) || (28 ≤ n && n ≤ 32) || n == 0x1680 ||
    (0x2000 ≤ n && n ≤ 0x200a && n != 0x2007) ||
    n == 0x2028 || n == 0x2029 || n == 0x205f || n == 0x3000

/-- Remove whitespace at both ends, preserving interior whitespace. -/
def trim (s : String) : String :=
  String.ofList ((s.toList.dropWhile whitespace).reverse.dropWhile whitespace).reverse

/-- True for empty and whitespace-only strings. -/
def blank? (s : String) : Bool := s.toList.all whitespace

private theorem dropWhile_eq_of_append {p : Char → Bool} {xs ys zs : List Char}
    (happ : ys ++ zs = xs) (hall : ys.all p) (hhead : zs.head?.any p = false) :
    xs.dropWhile p = zs := by
  rw [← happ, List.dropWhile_append_of_pos (List.all_eq_true.mp hall)]
  cases zs with
  | nil => rfl
  | cons z zs => simp_all

private theorem toList_dropWhile (p : Char → Bool) (s : String.Slice) :
    (s.dropWhile p).copy.toList = s.copy.toList.dropWhile p := by
  refine (dropWhile_eq_of_append (ys := (s.takeWhile p).copy.toList) ?_ ?_ ?_).symm
  · rw [← String.toList_append, String.Slice.takeWhile_append_dropWhile]
  · rw [← String.Slice.all_bool_eq, String.Slice.all_takeWhile]
  · rw [← String.Slice.startsWith_bool_eq_head?, String.Slice.startsWith_dropWhile]

private theorem toList_dropEndWhile (p : Char → Bool) (s : String.Slice) :
    (s.dropEndWhile p).copy.toList = (s.copy.toList.reverse.dropWhile p).reverse := by
  refine List.reverse_eq_iff.mp
    (dropWhile_eq_of_append (ys := (s.takeEndWhile p).copy.toList.reverse) ?_ ?_ ?_).symm
  · rw [← List.reverse_append, ← String.toList_append,
      String.Slice.dropEndWhile_append_takeEndWhile]
  · rw [List.all_reverse, ← String.Slice.revAll_bool_eq, String.Slice.revAll_takeEndWhile]
  · rw [List.head?_reverse, ← String.Slice.endsWith_bool_eq_getLast?,
      String.Slice.endsWith_dropEndWhile]

-- Scan the string in place at runtime without changing the proof API.
private def trimSlice (s : String) : String :=
  ((s.toSlice.dropWhile whitespace).dropEndWhile whitespace).copy

@[csimp] private theorem trim_eq_trimSlice : @trim = @trimSlice := by
  funext s
  apply String.toList_injective
  simp only [trim, trimSlice, toList_dropEndWhile, toList_dropWhile, String.toList_ofList,
    String.copy_toSlice]

private def blankScan (s : String) : Bool := s.all whitespace

@[csimp] private theorem blank_eq_blankScan : @blank? = @blankScan := by
  funext s
  simp [blank?, blankScan]

/-- Join strings with exactly one separator between fields, returning "" for no fields. -/
def join (sep : String) (xs : List String) := sep.intercalate xs

/-- Split on a literal separator, dropping trailing empty fields. An empty separator
splits into Unicode scalars. Empty input always yields one empty field. -/
def split (s sep : String) : List String :=
  if s == "" then [""]
  else if sep == "" then s.toList.map String.singleton
  else ((s.splitOn sep).reverse.dropWhile String.isEmpty).reverse

/-- Replace all non-overlapping literal matches. An empty pattern matches at
every scalar boundary, including both ends. -/
def replace (s pat replacement : String) : String :=
  if pat == "" then replacement ++ String.join (s.toList.map (fun c => String.singleton c ++ replacement))
  else join replacement (s.splitOn pat)

/-- Uppercase ASCII letters, leaving other scalars unchanged. -/
def upper (s : String) := s.toUpper

/-- Lowercase ASCII letters, leaving other scalars unchanged. -/
def lower (s : String) := s.toLower

@[simp] theorem blank_iff (s : String) : blank? s ↔ ∀ c ∈ s.toList, whitespace c := by
  simp [blank?]

theorem trim_toList (s : String) : (trim s).toList =
    ((s.toList.dropWhile whitespace).reverse.dropWhile whitespace).reverse := by simp [trim]

theorem trim_of_blank {s : String} (h : blank? s) : trim s = "" := by
  have he : s.toList.dropWhile whitespace = [] := by
    replace h := (blank_iff s).mp h
    generalize s.toList = xs at *
    induction xs with
    | nil => rfl
    | cons c cs ih =>
      simp only [List.forall_mem_cons] at h
      simp [List.dropWhile, h.1, ih h.2]
  simp [trim, he]

@[simp] theorem join_nil (sep : String) : join sep [] = "" := String.intercalate_nil

@[simp] theorem join_singleton (sep s : String) : join sep [s] = s := String.intercalate_singleton

theorem join_cons_cons (sep x y : String) (xs : List String) :
    join sep (x :: y :: xs) = x ++ sep ++ join sep (y :: xs) := by
  simp [join, String.intercalate_cons_cons, String.append_assoc]

@[simp] theorem split_empty (sep : String) : split "" sep = [""] := by simp [split]

theorem split_literal {s sep : String} (hs : s ≠ "") (hp : sep ≠ "") :
    split s sep = ((s.splitOn sep).reverse.dropWhile String.isEmpty).reverse := by
  simp [split, hs, hp]

theorem split_last_nonempty {s sep field : String} (hs : s ≠ "") (hp : sep ≠ "")
    (h : (split s sep).getLast? = Option.some field) : field.isEmpty = false := by
  rw [split_literal hs hp, List.getLast?_reverse] at h
  have last := List.head?_dropWhile_not String.isEmpty (s.splitOn sep).reverse
  rw [h] at last
  exact last

theorem replace_literal (s pat r : String) (hp : pat ≠ "") :
    replace s pat r = join r (s.splitOn pat) := by simp [replace, hp]

@[simp] theorem upper_toList (s : String) : (upper s).toList = s.toList.map Char.toUpper := by
  simp [upper, String.toUpper]

@[simp] theorem lower_toList (s : String) : (lower s).toList = s.toList.map Char.toLower := by
  simp [lower, String.toLower]

end Leanclove.Str
