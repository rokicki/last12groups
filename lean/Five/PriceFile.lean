import Five.Fees

/-! Read the original integer table. Missing entries default to zero.
The two search hints are handled separately. -/
namespace Crown.Frame.Sight
open List Col
variable {α : Type} {u v : Nat} {c : Col} {s t : Tone}

open Class12 (roll)


namespace PriceInput
abbrev Section := List (List Int)

def table (s : String) : Std.HashMap String Section :=
  let f (p : String × Std.HashMap String Section) (l : String) :=
    if l.isEmpty then p
    else if l.front.isAlpha then (l,p.2.insert l [])
    else (p.1,p.2.insert p.1 (((l.splitOn " ").filterMap String.toInt?) :: p.2.getD p.1 []))
  ((s.splitOn "\n").foldl f ("",∅)).2

def one (r : Section) : Std.HashMap Nat Int := Std.HashMap.ofList (r.filterMap fun
  | [i,v] => some (i.toNat,v)
  | _ => none)

def two (r : Section) : Std.HashMap Pin Int := Std.HashMap.ofList (r.filterMap fun
  | [i,j,v] => some ((i.toNat,j.toNat),v)
  | _ => none)

def pos (r : Section) : Std.HashMap Pin Nat := Std.HashMap.ofList (r.filterMap fun
  | [i,j,v] => some ((i.toNat,j.toNat),v.toNat)
  | _ => none)

def read (s : String) : Fees :=
  let t := table s
  let rows := fun k => t.getD k []
  let special := Std.HashMap.ofList ((rows "special").filterMap fun
    | [j,n,i,v] => some ((j.toNat+1,n.toNat,i.toNat),v)
    | _ => none)
  let exc := Std.HashSet.ofList ((rows "except").filterMap fun
    | [i,n,k] => some (i.toNat,pairKey n.toNat k.toNat)
    | _ => none)
  let bands := (rows "band").filterMap fun
    | [i,n,k,v] => some ((i,n.toNat,k.toNat),v)
    | _ => none
  ⟨one (rows "edge"),two (rows "low"),two (rows "single"),two (rows "member"),
   one (rows "high"),special,two (rows "angle"),pos (rows "rim"),exc,pos (rows "apex"),
   Std.HashMap.ofList bands,Std.HashSet.ofList (bands.map (fun b => b.1.1.natAbs))⟩

end PriceInput

def tariffs := PriceInput.read (include_str "../../hard/proof/search/crown5/prices.txt")

end Crown.Frame.Sight
