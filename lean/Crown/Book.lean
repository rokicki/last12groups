import Crown.Digits

/-! The unit and four kinds of class 1 transfer, with predicates for
the data which have to be present in the table. -/
namespace Crown.Frame
open List Col
open Class12 (D Row Rows Paint par par_perm Integral Exact roll roll_perm
  Motion Rotates Rotations on_set injective_on map_extends nodup_cons_parts
  row_sub allperm par_point par_map par_xor par_agree)
variable {d : Job} {F : Frame d} {u : F.Names} {P Q : Rows} {r s : Row} {n : Int}

namespace One
open Net (hit)

def scale : Int := 100000000
abbrev RimLink := Nat × Nat

structure Book where
  amounts : Std.HashMap Nat Int
  hints : Std.HashMap Nat (List Int)
  links : Std.HashSet RimLink
  deriving Inhabited

def Book.query (B : Book) (k : Nat) := B.amounts.getD k 0
def Book.possible (B : Book) (q : Corner) := B.hints.getD q.localID []
def Book.single (B : Book) (q : Corner) := B.query (4*q.key)
def Book.direct (B : Book) (p : Direct) := B.query (4*p.key+1)
def Book.potential (B : Book) (n : Nat) := B.query (4*n+2)
def Book.extra (B : Book) (p : RimLink) := B.query (4*((p.1 <<< 96)+p.2)+3)

def Book.sees (B : Book) (q : Corner) :=
  B.amounts.contains (4*q.key) && (B.possible q).contains q.a
def Book.supplies (B : Book) (p : Direct) := B.amounts.contains (4*p.key+1)
def Book.joins (B : Book) (p : RimLink) := B.links.contains p

def unpack (n : Nat) : Nat × Int :=
  (n >>> 32,Int.ofNat (n % 4294967296) - 2147483648)

def offerHint (n : Nat) : Nat × Int :=
  (n >>> 55,Int.ofNat ((n >>> 34) % 65536) - 3)

def unpackLink (n : Nat) : RimLink :=
  (n >>> 98,(n >>> 2) % (1 <<< 96))

def priceBook (packets : List Nat) : Book :=
  let values := packets.map unpack
  let keys := values.map Prod.fst
  let hints := distinct ((keys.filter (fun n => n%4 == 0)).map offerHint)
  let links := (keys.filter (fun n => n%4 == 3)).map unpackLink
  ⟨Std.HashMap.ofList values,gather Prod.fst Prod.snd hints,Std.HashSet.ofList links⟩

/-- A vertex of a plain triangle. The neighbors' stars point at the payer. -/
def singleKey (i : Col) (h : Bool) (x y : Tone) (s : Ink) (p : Int)
    (u v : Guest) : Corner :=
  ⟨i,h,s,exterior u.fan v.fan,x,y,p,cornerID (nextCol h i) h u.prev,
    cornerID (nextCol (!h) i) h v⟩

/-- A marked pair. The middle spoke points to a four. -/
def doubleKey (i : Col) (h : Bool) (x y : Tone) (p u f v : Guest) : Direct :=
  ⟨nextCol (!h) i,h,f.fan,p,v.next,u.prev,y,x⟩

/-- An optional three-face sector. The scope of each edge agrees at
the two consecutive sectors which share it. -/
def tripleKey (i : Col) (h : Bool) (x y : Tone) (mark : Bool)
    (u v start finish : Guest) : RimLink :=
  (linkCode i h x mark u start,linkCode (nextCol (!h) i) h y (!mark) finish v)
end One
end Crown.Frame
