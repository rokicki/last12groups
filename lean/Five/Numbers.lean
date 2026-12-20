import Five.Anchor
/-! Numerical data for the class 5 tables. A star has six bits per
spoke. The high bit is the mark. -/
namespace Crown.Frame.Sight
open List Col
variable {α : Type} {u v : Nat} {c : Col} {s t : Tone}

open Class12 (roll)

def readTone (p : Nat) :=
  if p ≤ 4 then Tone.one (Packet.ink (p-1))
  else Tone.two (Packet.ink ((p-6)/5)) (Packet.ink ((p-6)%5))

def readStar (n : Nat) : Star :=
  if n=0 then [] else
    ⟨readTone (n%32),n%64 ≥ 32⟩ :: readStar (n/64)
termination_by n
decreasing_by omega

def basisList := (Packet.read (include_str "../cert/base5.txt")).map readStar
def basis : Basis := Std.HashSet.ofList basisList

end Crown.Frame.Sight
