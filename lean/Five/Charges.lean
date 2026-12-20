import Five.Pairs
import Crown.Lower

/-! A charge at an external edge carries its untagged index and
its location. At a low member keep the entire group and position. -/
namespace Crown.Frame.Sight
open List Col
variable {α : Type} {u v : Nat} {c : Col} {s t : Tone}

open Class12 (roll)

variable {P : Fees} {C : Registry} {S : Stock} {b : Bundle} {p : Pin} {G : Graph} {e : Line}


def unsigned (w : Int) := w.natAbs / 16
def stub (w : Int) := signed (decide (0<w)) (unsigned w : Int)

structure Post where
  group : List Nat
  pin : Pin
  deriving DecidableEq, Hashable, Repr

namespace Post
def idAt (a : Post) : Pin := (peek a.group a.pin.1,a.pin.2)
def many (a : Post) := !(a.group.length==1)
def denies (C : Registry) (a : Post) (u : Pin) :=
  a.many && cannotMeet (C.rings a.group) a.pin.1 a.pin.2 (C.rose u)
end Post

inductive Origin where
  | low (a : Post)
  | high (j k : Nat)
  deriving DecidableEq, Hashable, Repr

structure Charge where
  code : Int
  cost : Int
  place : Origin
  deriving DecidableEq, Hashable, Repr

def Bundle.post (b : Bundle) (p : Pin) : Post := ⟨b.q,p⟩

def Bundle.chargeAt (P : Fees) (b : Bundle) (p : Pin) : Charge :=
  ⟨stub (b.w p),P.extra (b.idAt p) b.member,.low (b.post p)⟩

def highCharge (P : Fees) (j k : Nat) (w : Int) : Charge :=
  ⟨stub w,P.upper j k (unsigned w),.high j k⟩

def charges (P : Fees) (S : Stock) :=
  let s := harvest S.low fun b => (outside b.ss).map (b.chargeAt P)
  (harvest S.high (fun g => g.lines.map fun e => highCharge P g.j e.pos e.code) s).toList

theorem low_charge (a : b ∈ S.low) (e : p ∈ outside b.ss) :
    b.chargeAt P p ∈ charges P S :=
  Std.HashSet.mem_toList.mpr (in_harvest (.inl (in_harvest (.inr ⟨_,a,mem_map_of_mem e⟩))))

theorem high_charge (a : G ∈ S.high) (m : e ∈ G.lines) :
    highCharge P G.j e.pos e.code ∈ charges P S :=
  Std.HashSet.mem_toList.mpr (in_harvest (.inr ⟨_,a,mem_map_of_mem m⟩))

def conflicts (C : Registry) (N : Blocks) (a b : Post) :=
  N.contains (a.idAt,b.idAt) || a.denies C b.idAt || b.denies C a.idAt

def threeAt (w : Star) (e : Edge) (t : Nat) :=
  if t=0 then e.b.star
  else if t=1 then e.r.star
  else if t+1=w.length then e.l.star
  else []

def partialView (w : Star) (e : Edge) : Rose :=
  ⟨w,(range w.length).map (threeAt w e)⟩

def highClash (C : Registry) (j k : Nat) (h : Bool) (w : Int) (p : Pin) :=
  if j=0 then false else
    let s := (phase (C.M.get (j-1)) k).w
    signs.all fun f =>
      let d := frontEdge C.D (16*w.natAbs) h f
      if d.q = Star.now s then
        let v := partialView s d
        if h then combined v ((C.rose p).turn .y) else combined (C.rose p) (v.turn .y)
      else true

def mismatch (C : Registry) (N : Blocks) (u v : Charge) :=
  match u.place,v.place with
  | .low a,.low b => conflicts C N a b
  | .high j k,.low a => highClash C j k true u.code a.idAt
  | .low b,.high j k => highClash C j k false v.code b.idAt
  | .high _ _,.high _ _ => false

def compareEnds (C : Registry) (N : Blocks) (l : List Charge) :=
  let m := indexBy Charge.code l
  let prices := Frame.collect l Charge.code Charge.cost
  l.all fun u =>
    decide (u.code ≤ 0) || floorTest prices (-u.code) (-u.cost) ||
    (choices m (-u.code)).all fun v =>
      decide (0 ≤ u.cost+v.cost) || mismatch C N u v

def edgeTest (C : Registry) (P : Fees) (S : Stock) :=
  compareEnds C (rejected C) (charges P S)

end Crown.Frame.Sight
