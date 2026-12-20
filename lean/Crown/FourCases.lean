import Crown.Corner
/-! Check degrees four and record the two possible end charges for
the open patches. Each corner can see its immediate predecessor and
successor in the cycle. -/
namespace Crown.Frame
open List Col
open Class12 (D Row Rows Paint par par_perm Integral Exact roll roll_perm
  Motion Rotates Rotations on_set injective_on map_extends nodup_cons_parts
  row_sub allperm par_point par_map par_xor par_agree)
variable {d : Job} {F : Frame d} {u : F.Names} {P Q : Rows} {r s : Row} {n : Int}

namespace One
open Net (hit)


structure Ends where
  starts : Std.HashMap Nat Int
  stops : Std.HashMap Nat Int
  deriving Inhabited

def Ends.start (e : Ends) (n : Nat) := e.starts.getD n (100*scale)
def Ends.stop (e : Ends) (n : Nat) := e.stops.getD n (100*scale)

structure Place where
  i : Col
  h : Bool
  w : Star
  deriving Inhabited,Repr,DecidableEq

def Place.next (p : Place) : Place := ⟨p.i,!p.h,roll p.w⟩
def Place.prev (p : Place) : Place := ⟨p.i,!p.h,unroll p.w⟩
def Place.j (p : Place) := nextCol p.h p.i
def Place.k (p : Place) := nextCol (!p.h) p.i
def Place.slot (p : Place) := socket p.i p.h p.w
def Place.who (p : Place) (m : Catalog) := guests m p.slot
def Place.pass (p : Place) (u v : Guest) :=
  compatible p.i p.h (hit p.w.length 6) (Star.was p.w) (Star.now p.w) (Star.now (roll p.w))
    u.fan v.fan
def Place.outs (p : Place) (u v : Guest) : List Tone :=
  if u.fan.isEmpty && v.fan.isEmpty then
    (palette p.i).filter (apart (Star.now p.w))
  else [exterior u.fan v.fan]
def Place.rims (p : Place) (u v : Guest) :=
  if p.pass u v then p.outs u v else []

structure Piece where
  atGap : Guest
  outer : Tone
  deriving Inhabited,Repr,DecidableEq

def bill (p : Place) (a b c : Piece) : Direct :=
  ⟨p.i,p.h,p.w,b.atGap,a.atGap,c.atGap,a.outer,b.outer⟩

def Place.rimKey (p : Place) (a b : Piece) :=
  linkCode p.j p.h a.outer true b.atGap.next a.atGap.prev

def Place.endsAt (p : Place) (c : Piece) :=
  c.outer == .one .o && Star.now p.w == twin .o .o && Star.now (roll (roll p.w)) == same p.i

def Place.beginAt (p : Place) (c d : Piece) :=
  p.endsAt c && c.atGap.tag == -1 && looksRect p.k d.atGap

def Place.finishAt (p : Place) (c d : Piece) :=
  p.endsAt c && d.atGap.tag == -1 && looksRect p.j c.atGap

def fourTest (B : Book) (E : Ends) (p : Place) (a b c d : Piece) :=
  let u := bill p d a b
  let v := bill p.next a b c
  let w := bill p.next.next b c d
  let x := bill p.next.next.next c d a
  !(B.supplies u && B.supplies v && B.supplies w && B.supplies x) ||
    (decide (2*scale ≤ B.direct u + B.direct v + B.direct w + B.direct x) &&
    (!p.beginAt c d || decide (E.start (p.rimKey a b) ≤ B.direct w + B.direct v)) &&
    (!p.finishAt c d || decide (E.stop (p.rimKey a b) ≤ B.direct x + B.direct u)))

abbrev SideTable := Std.HashMap Guest (List (Guest × Tone))
def Place.sideTable (p : Place) (m : Catalog) : SideTable :=
  let l := p.next.who m
  let pairs := (p.who m).flatMap (fun u => l.flatMap (fun v =>
    (p.rims u v).map (fun t => (u,v,t))))
  gather Prod.fst Prod.snd pairs

def fourChecks (B : Book) (E : Ends) (m : Catalog) (p : Place) :=
  let u := p.sideTable m
  let v := p.next.sideTable m
  let w := p.next.next.sideTable m
  let x := p.next.next.next.sideTable m
  (p.who m).all fun a =>
    (choices u a).all fun b =>
    (choices v b.1).all fun c =>
    (choices w c.1).all fun d =>
    (choices x d.1).all fun e =>
    e.1 != a || fourTest B E p ⟨a,b.2⟩ ⟨b.1,c.2⟩ ⟨c.1,d.2⟩ ⟨d.1,e.2⟩

def allFours (B : Book) (E : Ends) :=
  let m := catalog .C1
  colors.all fun i => signs.all fun h => (fourStars i h).all fun w =>
    fourChecks B E m ⟨i,h,w⟩

end One
end Crown.Frame
