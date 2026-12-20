import Crown.SmallRoots

/-! All payments for payers of degree at least twelve. The state on
a free spoke only needs the two lists straddling that spoke and the
anchored guest. -/
namespace Crown.Frame
open List Col
open Class12 (D Row Rows Paint par par_perm Integral Exact roll roll_perm
  Motion Rotates Rotations on_set injective_on map_extends nodup_cons_parts
  row_sub allperm par_point par_map par_xor par_agree)
variable {d : Job} {F : Frame d} {u : F.Names} {P Q : Rows} {r s : Row} {n : Int}

namespace One
open Net (hit)


def sites (i : Col) (h : Bool) := palette (nextCol (!h) i)
def plainSide (i : Col) (h : Bool) (p : Tone) :=
  (sites i h).filter (apart p)

def highGate (m : Catalog) (i : Col) (h mark : Bool) (p q : Tone) : Gate :=
  let s := Socket.mk i h false mark (!mark && p.pair) (!mark && q.pair) p q
  ⟨s,high (-3),guests m s⟩

def highSingle (m : Catalog) (i : Col) (h : Bool) (t : Ink) :=
  let q := Tone.one t
  (plainSide i h q).flatMap fun l => (plainSide i (!h) q).flatMap fun r =>
    singlesAt (highGate m i h false l q) (highGate m i (!h) false q r)

def highDouble (m : Catalog) (i : Col) (h : Bool) (q : Tone) :=
  let s := q.flip i
  (plainSide i h q).flatMap fun l => (plainSide i h s).flatMap fun r =>
    doublesAt (highGate m i h false l q) (highGate m i (!h) true q s)
      (highGate m i h false s r)

def red (b : Bool) := if b then zeroPair else Tone.one .o

def highTriple (m : Catalog) (i : Col) (h b : Bool) :=
  let p := red b
  let q := same i
  let s := red (!b)
  (plainSide i h p).flatMap fun l => (plainSide i (!h) s).flatMap fun r =>
    triplesAt (highGate m i h false l p) (highGate m i (!h) b p q)
      (highGate m i h (!b) q s) (highGate m i (!h) false s r)

def highCases (m : Catalog) (i : Col) (h : Bool) :=
  (inks.flatMap (highSingle m i h)) ++
  ((doubles (nextCol (!h) i)).flatMap (highDouble m i h)) ++
  (signs.flatMap (highTriple m i h))

def highList :=
  let m := catalog .C1
  colors.flatMap fun i => signs.flatMap (highCases m i)

def blockUnit : Int := 80000000
def rateUnit : Int := 20000000

structure Road where
  src : Nat
  dst : Nat
  len : Nat
  step : Int
  loss : Int
  deriving DecidableEq,Hashable,Repr,Inhabited

def toll (B : Book) (e : Arc) : Int :=
  (e.len:Int)*blockUnit + B.potential e.dst - B.potential e.src - e.cash.pay B

def road (B : Book) (e : Arc) : Road := ⟨e.src,e.dst,e.len,e.step,toll B e⟩

def roads (B : Book) := distinct (highList.map (road B))

def Road.valid (r : Road) := decide (0 ≤ r.loss ∧ 1 ≤ r.len ∧ r.len ≤ 3 ∧ r.step≠0)
def highPrices (B : Book) :=
  highList.all fun e => e.cash.known B && (road B e).valid
end One
end Crown.Frame
