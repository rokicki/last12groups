import Crown.Role
/-! Numerical names for class 1 data. These functions need no
injectivity hypotheses, since the tests refer to the same names. -/
namespace Crown.Frame
open List Col
open Class12 (D Row Rows Paint par par_perm Integral Exact roll roll_perm
  Motion Rotates Rotations on_set injective_on map_extends nodup_cons_parts
  row_sub allperm par_point par_map par_xor par_agree)
variable {d : Job} {F : Frame d} {u : F.Names} {P Q : Rows} {r s : Row} {n : Int}

namespace One
open Net (hit)

def turnInk (i : Col) (s : Ink) : Ink :=
  match i,s with
  | x,v => v
  | _,.o => .o
  | y,.i | z,.j => .k
  | y,.j | z,.k => .i
  | y,.k | z,.i => .j

def number (i : Col) : Tone -> Nat
  | .one s => (turnInk i s).code + 1
  | .two s t =>
    let a := (turnInk i s).code
    let b := (turnInk i t).code
    6 + 5*(min a b) + max a b

def encode (i : Col) (w : Star) :=
  w.foldl (fun n a => 32*n + number i a.tone) 1

def mask (w : Star) := w.foldr (fun a k => a.mark.toNat + 2*k) 0

def surname (i : Col) (w : Star) := encode i w + (mask w <<< 35)

def index (v : Int) : Nat := (v+3).toNat
def signature (i : Col) (w : Guest) :=
  if w.fan.isEmpty then index w.tag else surname i w.fan + 3

def portrait (i : Col) (h : Bool) (w : Guest) :=
  if w.fan.isEmpty then index w.tag else
    let u := if h then w.fan else w.fan.reverse
    let m := if h then mask w.fan else mask (unroll w.fan.reverse)
    encode i u + (m <<< 35) + 3

def opposite3 (h : Bool) (w : Star) :=
  let t := (w.drop 2).take 3
  if h then t else t.reverse

def cornerID (i : Col) (h : Bool) (w : Guest) : Int :=
  if w.fan.isEmpty then w.tag else Int.ofNat (encode i (opposite3 h w.fan))

def rectangleID : Int := 57394

def rectangle (i : Col) (h : Bool) : Star :=
  let t : Star := [⟨.one .o,false⟩,⟨same (nextCol h i),false⟩,
    ⟨same (nextCol (!h) i),true⟩]
  t ++ t

def looksRect (i : Col) (w : Guest) : Bool :=
  w.fan.length == 6 && (List.range 6).any fun k =>
    pivot k w.fan == rectangle i true || pivot k w.fan == rectangle i false

def special (i : Col) (h : Bool) (w : Guest) :=
  w.fan == rectangle i h

theorem rectangle_tag (i : Col) (h : Bool) (t : Int) :
    cornerID i h ⟨rectangle i h,t⟩ = rectangleID := by
  cases i <;> cases h <;> rfl

structure Corner where
  i : Col
  h : Bool
  ink : Ink
  far : Tone
  before : Tone
  after : Tone
  a : Int
  b : Int
  c : Int
  deriving DecidableEq, Hashable, Repr, Inhabited

def Corner.rotate (q : Corner) : Corner :=
  ⟨nextCol q.h q.i,q.h,q.ink,q.after,q.far,q.before,q.b,q.c,q.a⟩

def Corner.localID (q : Corner) :=
  let b := number q.i (if q.h then q.after else q.before)
  let c := number q.i (if q.h then q.before else q.after)
  ((turnInk q.i q.ink).code * 32 + b) * 32 + c

def Corner.key (q : Corner) :=
  let f := if 0 < q.b ∨ 0 < q.c then number q.i q.far else 0
  let l := if q.h then q.b else q.c
  let r := if q.h then q.c else q.b
  (((q.localID * 32 + f) * 65536 + index q.a) * 65536 + index l) * 65536 + index r

structure Direct where
  i : Col
  h : Bool
  four : Star
  payer : Guest
  left : Guest
  right : Guest
  before : Tone
  after : Tone
  deriving DecidableEq, Hashable, Repr, Inhabited

def Direct.key (p : Direct) :=
  let big := p.payer.fan.isEmpty
  let w := if big then p.four else p.payer.fan
  let u := if big then number p.i p.before else 0
  let v := if big then number p.i p.after else 0
  let mode := (p.h.toNat * 8 + index p.payer.tag)*1024 + u*32 + v
  let x := (mode <<< 42) + surname p.i w
  let y := (x <<< 42) + signature p.i p.left
  (y <<< 42) + signature p.i p.right

def linkCode (i : Col) (h : Bool) (t : Tone) (marked : Bool) (left right : Guest) :=
  let j := nextCol h i
  let col := if h then i else j
  let l := portrait j h left
  let r := portrait i h right
  let a := if h then l else r
  let b := if h then r else l
  let mode := (number col t * 2 + marked.toNat)*2 + h.toNat
  ((((mode <<< 42) + a) <<< 42) + b)

def sourceCode (i : Col) (h : Bool) (before after : Tone) (v : Guest) :=
  let mode := ((!h).toNat*32 + number i before)*32 + number i after
  (mode <<< 42) + signature i v
end One
end Crown.Frame
