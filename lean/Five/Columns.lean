import Five.Book

/-! The low records and edge keys have the same indices as the
integer transfers. Stars are shared between records. -/
namespace Crown.Frame.Sight
open List Col
variable {α : Type} {u v : Nat} {c : Col} {s t : Tone}

open Class12 (roll)


def slots := ((Packet.read (include_str "../cert/slots5.txt")).map readStar).toArray
def slot (x : Nat) := slots[x%4096]?.getD []
def readSites (n x : Nat) : List Site :=
  match n with
  | 0 => []
  | n+1 => ⟨slot x,readTone (x/4096%32)⟩ :: readSites n (x/131072)

def readRecord (x : Nat) : Low :=
  let s := slot x
  ⟨s,readSites s.length (x/4096)⟩

def readExtra (x : Nat) := if x%32 = 0 then none else some (readTone (x%32))

def readKey (x : Nat) : Key :=
  ⟨slot x,slot (x >>> 12),slot (x >>> 24),slot (x >>> 36),
    readTone ((x >>> 48) % 32),readTone ((x >>> 53) % 32),readExtra (x >>> 58),readExtra (x >>> 63)⟩

def lows := Book.ofList ((Packet.read (include_str "../cert/low5.txt")).map readRecord)
def keys := Book.ofList ((default : Key)::(Packet.read (include_str "../cert/keys5.txt")).map readKey)

end Crown.Frame.Sight
