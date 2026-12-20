import Five.Depth

/-! Read one of the long walks about a vertex. For each of the
three possible colors, try all starting positions for cuts and
check the pair exclusions at the corresponding spokes. -/
namespace Crown.Frame.Sight
open List Col
variable {α : Type} {u v : Nat} {c : Col} {s t : Tone}

open Class12 (roll)

variable {P : Fees} {C : Registry} {S : Stock} {b : Bundle} {p : Pin} {G : Graph} {e : Line}

variable {s : Loop} {k : Nat} {x y z : Int} {a d i j : Nat}

variable {n : Nat} {l : List Arc} {r : Arc}

def Glyph.dot (e : Glyph) : Dot := ⟨e.tone,e.near.length==4⟩
def Glyph.degree (e : Glyph) := if e.near.isEmpty then 8 else e.near.length

def cutHere (B : Bans) (i : Col) (l : List Glyph) :=
  let w := restar i true (l.map Glyph.dot)
  let x := head l
  clearSide B i x.h w (restar i true x.near) &&
    allowed i x.h w (l.map Glyph.degree)

def noCut (B : Bans) (l : List Glyph) :=
  let L := walk roll l l.length
  colors.any fun i => L.all (cutHere B i)

def farTest (B : Bans) (l : List Arc) :=
  let g := residuals l
  g.all Leg.paid && (Route.cheap g).all (fun p => !noCut B (p.map Leg.glyph))

end Crown.Frame.Sight
