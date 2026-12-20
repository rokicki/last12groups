import Five.Registry
import Five.Columns
import Crown.Certified

namespace Crown.Frame.Sight
open List Col
variable {α : Type} {u v : Nat} {c : Col} {s t : Tone}

open Class12 (roll)


def directory : Registry where
  L := lows
  D := keys
  M := Book.ofList (basisList.drop 60)
  base := basisList
  tab := catalog .C5
  bans := exclusions .C5
  denied := Std.HashSet.ofList (Packet.read (include_str "../cert/skip5.txt"))

end Crown.Frame.Sight
