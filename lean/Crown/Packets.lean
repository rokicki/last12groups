import Crown.Bans
/-! Packets are untrusted integers. The theorem is about exactly
the patterns which decode and pass the disk test. -/
namespace Crown.Frame
open List Col
open Class12 (D Row Rows Paint par par_perm Integral Exact roll roll_perm
  Motion Rotates Rotations on_set injective_on map_extends nodup_cons_parts
  row_sub allperm par_point par_map par_xor par_agree)
variable {d : Job} {F : Frame d} {u : F.Names} {P Q : Rows} {r s : Row} {n : Int}

namespace Packet
def ink (n : Nat) : Ink :=
  match n%4 with
  | 0 => .o | 1 => .i | 2 => .j | _ => .k

def col (n : Nat) : Col :=
  match n%4 with
  | 1 => .x | 2 => .y | _ => .z

def cluesAux (i : Col) (h : Bool) (s : Ink) (n : Nat) : Nat -> Clues
  | 0 => []
  | k+1 => ⟨h,nextCol h i,n%8 >= 4,ink n,s⟩ ::
      cluesAux i (!h) (ink n) (n/8) k

def clues (i : Col) (h : Bool) (n k : Nat) := cluesAux i h (ink (n >>> (3*(k-1)))) n k

def moves (n : Nat) : Nat -> List Move
  | 0 => []
  | k+1 => ⟨n%8 >= 4,ink n,(n/8)%32⟩ :: moves (n/256) k

def script (n : Nat) : Program :=
  ⟨col (n/8),(n/4)%2 == 1,ink n,moves (n/1024) ((n/32)%32)⟩

def disk (n : Nat) : Disk :=
  let i := col n
  let h := (n/4)%2 == 1
  let m := (n/8)%16
  let l := (n/128)%16
  let k := (n/2048)%16
  let e := (n/32768)%32
  let a := n/1048576
  let b := a >>> (3*m)
  let c := b >>> (3*l)
  let u := clues i h a m
  let v := clues (nextCol h i) (if k=0 then !h else h) b l
  if k=0 then .edge i h u v (if e=0 then none else some (e-1)) (script c)
  else .face i h u v (clues (nextCol (!h) i) h c k) (script (c >>> (3*k)))

def read (s : String) := (s.splitOn "\n").filterMap String.toNat?

def decode (l : List Nat) := l.map disk
def test (d : Job) (l : List Nat) : Bool := l.all (fun n => (disk n).valid d)

theorem verified {l : List Nat} {T : Net F} (t : T.Best) (p : test d l) :
    T.Avoids (bans (decode l)) := by
  apply t.avoid
  rw [decode,all_map]
  exact p
end Packet

end Crown.Frame
