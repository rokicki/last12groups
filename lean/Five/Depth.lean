import Five.Potential

/-! Paths of at most 24 steps. A level records minimum loss by
endpoint and height. A guard can also use the minimum losses
from the other end. -/
namespace Crown.Frame.Sight
open List Col
variable {α : Type} {u v : Nat} {c : Col} {s t : Tone}

open Class12 (roll)


namespace Route
variable {i j k m n d : Nat} {a b : Leg} {p q l r g : List Leg} {x y z : Int}

def rev (a : Leg) : Leg := ⟨a.dst,a.src,-a.jump,a.loss,a.glyph⟩
def back (l : List Leg) := l.reverse.map rev
def rise (l : List Leg) := (l.map Leg.jump).sum
def loss (l : List Leg) := (l.map Leg.loss).sum
def cap (d : Nat) := (78 - 3*(d:Int))*unitFee

abbrev Index := Std.HashMap Nat (List Leg)
abbrev Point := Nat × Int
abbrev Level := Bounds Point
abbrev Stair := List Level
abbrev Guard := Nat → Point → Int → Bool

def table (g : List Leg) := indexBy Leg.src g
def blank (i : Nat) : Level := improve ∅ (i,0) 0
def sources (g : List Leg) := distinct (g.map Leg.src)
def starts (g : List Leg) := Frame.collect (sources g) (fun i => (i,(0:Int))) (fun _ => 0)

def relax (ok : Point → Int → Bool) (h c : Int) (m : Level) (e : Leg) :=
  let x := (e.dst,h+e.jump)
  let y := c+e.loss
  if 0 ≤ x.2 ∧ ok x y then improve m x y else m

def extend (G : Index) (ok : Point → Int → Bool) (m : Level) : Level :=
  m.toList.foldl (fun n t =>
    (choices G t.1.1).foldl (relax ok t.1.2 t.2) n) ∅

def last (l : Stair) : Level := l.headD ∅

def build (G : Index) (ok : Guard) (base : Level) : Nat → Stair
  | 0 => [base]
  | n+1 =>
    let l := build G ok base n
    extend G (ok (n+1)) (last l) :: l

def globalGate (k : Nat) (p : Point) (x : Int) :=
  decide (x < cap 12) && decide (p.2 ≤ 2*(24-(k:Int)))

def floors (g : List Leg) (G : Index) :=
  (build G globalGate (starts g) 24).reverse

def possible (m : Level) (p : Point) (room : Int) :=
  match m[p]? with
  | none => false
  | some c => decide (c < room)

def gate (l : Stair) (d : Nat) (k : Nat) (p : Point) (x : Int) :=
  possible (l.getD (d-k) ∅) p (cap d - x)

def half (G : Index) (l : Stair) (d i : Nat) :=
  build G (gate l d) (blank i) (d/2)

def trace (H : Index) : Stair → Point → Int → List (List Leg)
  | [],_,_ => []
  | v::t,p,b =>
    if possible v p b then
      if t.isEmpty then [[]] else
      (choices H p.1).flatMap fun e =>
        (trace H t (e.dst,p.2+e.jump) (b-e.loss)).map (cons e)
    else []

def joinAt (G H : Index) (u v : Stair) (budget : Int) (z : Point × Int) :=
  match (last v)[z.1]? with
  | none => []
  | some c =>
    if z.2+c < budget then
      (trace H u z.1 (budget-c)).flatMap fun p =>
        (trace G v z.1 (budget-loss p)).map fun q => back p ++ q
    else []

def joint (G H : Index) (u v : Stair) (budget : Int) :=
  (last u).toList.flatMap (joinAt G H u v budget)

def trips (G H : Index) (f r : Stair) (d i : Nat) :=
  if gate r d 0 (i,0) 0 && gate f d 0 (i,0) 0 then
    let u := half G r d i
    if (last u).isEmpty then [] else
      joint G H u (half H f d i) (cap d)
  else []

def degrees := [12,14,16,18,20,22,24]

def cheap (g : List Leg) :=
  let b := back g
  let G := table g
  let H := table b
  let f := floors g G
  let r := floors b H
  let l := sources g
  degrees.flatMap fun d => l.flatMap (trips G H f r d)

end Route
end Crown.Frame.Sight
