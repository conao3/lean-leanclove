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
