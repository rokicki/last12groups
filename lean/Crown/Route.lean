import Crown.RimCases
/-! Common transitions for short and long vertices. Each Arc stores
the payment, the number of faces, and the change in height. -/
namespace Crown.Frame
open List Col
open Class12 (D Row Rows Paint par par_perm Integral Exact roll roll_perm
  Motion Rotates Rotations on_set injective_on map_extends nodup_cons_parts
  row_sub allperm par_point par_map par_xor par_agree)
variable {d : Job} {F : Frame d} {u : F.Names} {P Q : Rows} {r s : Row} {n : Int}

namespace One
open Net (hit)


inductive Request where
  | flat (q : Corner)
  | pair (p : Direct)
  | rim (l : RimLink)
  deriving DecidableEq,Hashable,Repr

def Request.known (B : Book) : Request -> Bool
  | .flat q => B.sees q
  | .pair p => B.supplies p
  | .rim l => B.joins l

def Request.pay (B : Book) : Request -> Int
  | .flat q => B.single q
  | .pair p => B.direct p
  | .rim l => B.extra l

structure Arc where
  src : Nat
  dst : Nat
  len : Nat
  step : Int
  cash : Request
  deriving DecidableEq,Hashable,Repr

structure Gate where
  s : Socket
  own : Guest
  menu : List Guest
  deriving DecidableEq,Repr

def Gate.test (a b : Gate) (u v : Guest) :=
  compatible a.s.col a.s.pos (hit a.own.fan.length 6) a.s.prior a.s.after b.s.after u.fan v.fan

def Gate.state (a : Gate) (u : Guest) :=
  sourceCode a.s.col a.s.pos a.s.prior a.s.after u

def Gate.jump (a : Gate) :=
  load .C1 a.s.pos a.s.col a.s.after.first + load .C1 a.s.pos a.s.col a.s.after.last - signed a.s.pos 1

def Gate.corner (a : Gate) := cornerID a.s.col a.s.pos a.own

def Gate.flat (a b : Gate) (u v : Guest) : Arc :=
  ⟨a.state u,b.state v,1,a.jump,.flat
    (singleKey a.s.col a.s.pos a.s.prior b.s.after a.s.after.first a.corner u v)⟩

def Gate.direct (a b c : Gate) (u f v : Guest) : Arc :=
  ⟨a.state u,c.state v,2,a.jump+b.jump,.pair
    (doubleKey a.s.col a.s.pos a.s.prior c.s.after b.own u f v)⟩

def Gate.patch (a b c d : Gate) (u v : Guest) : Arc :=
  ⟨a.state u,d.state v,3,a.jump+b.jump+c.jump,.rim
    (tripleKey a.s.col a.s.pos a.s.prior d.s.after b.s.mark u v a.own d.own)⟩

def Gate.rect (a : Gate) (u : Guest) := a.s.mark || looksRect (nextCol a.s.pos a.s.col) u

def zeroPair := twin .o .o
def Gate.rim (a b c d : Gate) :=
  !a.s.mark && !d.s.mark && b.s.mark != c.s.mark &&
    a.s.after == (if b.s.mark then zeroPair else .one .o) &&
    b.s.after == same a.s.col && c.s.after == (if c.s.mark then zeroPair else .one .o)

def singlesAt (a b : Gate) :=
  a.menu.flatMap (fun u => (b.menu.filter (a.test b u)).map (a.flat b u))

def doublesAt (a b c : Gate) :=
  b.menu.flatMap fun f =>
    let r := (c.menu.filter (b.test c f))
    (a.menu.filter (fun u => a.test b u f)).flatMap fun u =>
      r.map (a.direct b c u f)

def triplesAt (a b c d : Gate) :=
  (b.menu.filter b.rect).flatMap fun f =>
    (c.menu.filter (fun g => c.rect g && b.test c f g)).flatMap fun g =>
      let r := (d.menu.filter (c.test d g))
      (a.menu.filter (fun u => a.test b u f)).flatMap fun u =>
        r.map (a.patch b c d u)

def stages (a b c d : Gate) :=
  if a.s.mark then [] else
  (if b.s.mark then doublesAt a b c else singlesAt a b) ++
  (if a.rim b c d then triplesAt a b c d else [])

def covered (B : Book) (l : List Arc) := l.all (fun e => e.cash.known B)

def Place.gate (p : Place) (m : Catalog) (f : Bans) : Gate :=
  let g := p.who m
  let u := if p.w.length == 8 then
    g.filter (fun n => n.fan.isEmpty || !f.contains (.edge p.i p.h p.w n.fan))
    else g
  ⟨p.slot,host p.i p.w,u⟩

def Place.moves (p : Place) (m : Catalog) (f : Bans) :=
  stages (p.gate m f) (p.next.gate m f) (p.next.next.gate m f) (p.next.next.next.gate m f)
end One
end Crown.Frame
