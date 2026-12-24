import Leanclove.Map

/-!
Lookups through the public functions of `Leanclove.Map` on `Int` keys and values, with the library laws
that `#assay` checks against wrong replacements of each lookup. Maps are built from entry lists, which
`#assay` can sample.
-/

namespace Audit

def lookup (entries : List (Int × Int)) (key : Int) : Option Int :=
  Leanclove.get (Std.HashMap.ofList entries) key

def getAssoc (entries : List (Int × Int)) (key value query : Int) : Option Int :=
  Leanclove.get (Leanclove.assoc (Std.HashMap.ofList entries) key value) query
theorem get_assoc (entries : List (Int × Int)) (key value query : Int) :
    getAssoc entries key value query = if key == query then some value else lookup entries query :=
  Leanclove.get_assoc _ key query value

def getDissoc (entries : List (Int × Int)) (key query : Int) : Option Int :=
  Leanclove.get (Leanclove.dissoc (Std.HashMap.ofList entries) key) query
theorem get_dissoc (entries : List (Int × Int)) (key query : Int) :
    getDissoc entries key query = if key == query then none else lookup entries query :=
  Leanclove.get_dissoc _ key query

def getUpdate (entries : List (Int × Int)) (key : Int) (f : Option Int → Int) (query : Int) :
    Option Int :=
  Leanclove.get (Leanclove.update (Std.HashMap.ofList entries) key f) query
theorem get_update_query (entries : List (Int × Int)) (key : Int) (f : Option Int → Int)
    (query : Int) :
    getUpdate entries key f query =
      if key == query then some (f (lookup entries key)) else lookup entries query :=
  Leanclove.get_update_query _ key query f

def getMerge (left right : List (Int × Int)) (key : Int) : Option Int :=
  Leanclove.get (Leanclove.merge (Std.HashMap.ofList left) (Std.HashMap.ofList right)) key
theorem get_merge (left right : List (Int × Int)) (key : Int) :
    getMerge left right key = (lookup right key).or (lookup left key) :=
  Leanclove.get_merge _ _ key

def getSelectKeys (entries : List (Int × Int)) (keys : List Int) (key : Int) : Option Int :=
  Leanclove.get (Leanclove.selectKeys (Std.HashMap.ofList entries) keys) key
theorem get_selectKeys (entries : List (Int × Int)) (keys : List Int) (key : Int) :
    getSelectKeys entries keys key = if keys.contains key then lookup entries key else none :=
  Leanclove.get_selectKeys _ keys key

def getZipmap (keys values : List Int) (key : Int) : Option Int :=
  Leanclove.get (Leanclove.zipmap keys values) key
theorem get_zipmap (keys values : List Int) (key : Int) :
    getZipmap keys values key =
      (keys.zip values).findSomeRev? fun (k, v) => if k == key then some v else none :=
  Leanclove.get_zipmap keys values key

def getGroupBy (f : Int → Int) (xs : List Int) (key : Int) : List Int :=
  (Leanclove.get (Leanclove.groupBy f xs) key).getD []
theorem getD_groupBy (f : Int → Int) (xs : List Int) (key : Int) :
    getGroupBy f xs key = xs.filter fun x => f x == key :=
  Leanclove.getD_groupBy f xs key

def getFrequencies (xs : List Int) (key : Int) : Option Nat :=
  Leanclove.get (Leanclove.frequencies xs) key
theorem get_frequencies (xs : List Int) (key : Int) :
    getFrequencies xs key =
      if xs.countP (fun x => x == key) = 0 then none else some (xs.countP fun x => x == key) :=
  Leanclove.get_frequencies xs key

def frequencyTotal (xs : List Int) : Nat := ((Leanclove.frequencies xs).toList.map Prod.snd).sum
theorem sum_frequencies (xs : List Int) : frequencyTotal xs = xs.length :=
  Leanclove.sum_frequencies xs

end Audit
