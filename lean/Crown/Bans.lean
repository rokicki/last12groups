import Crown.Couple
/-! Verified exclusions stored in a table of marked stars. -/
namespace Crown
deriving instance Hashable for Col, Ink, Tone
end Crown

namespace Crown.Frame
open List Col
open Class12 (D Row Rows Paint par par_perm Integral Exact roll roll_perm
  Motion Rotates Rotations on_set injective_on map_extends nodup_cons_parts
  row_sub allperm par_point par_map par_xor par_agree)
variable {d : Job} {F : Frame d} {u : F.Names} {P Q : Rows} {r s : Row} {n : Int}

deriving instance Hashable for Dot

inductive Pattern where
  | edge (i : Col) (h : Bool) (u v : Star)
  | face (i : Col) (h : Bool) (u v w : Star)
  deriving DecidableEq, Hashable, Repr

abbrev Bans := Std.HashSet Pattern

inductive Disk where
  | edge (i : Col) (h : Bool) (u v : Clues) (e : Option Nat) (s : Program)
  | face (i : Col) (h : Bool) (u v w : Clues) (s : Program)
  deriving Repr

def Disk.key : Disk -> Pattern
  | .edge i h a b _ _ => .edge i h (Clues.draw i a) (Clues.draw (nextCol h i) b)
  | .face i h a b c _ => .face i h (Clues.draw i a) (Clues.draw (nextCol h i) b)
    (Clues.draw (nextCol (!h) i) c)

def Disk.valid (d : Job) : Disk -> Bool
  | .edge i h u v n s => banPair d i h u v n s
  | .face i h u v w s => banTri d i h u v w s

def bans (l : List Disk) : Bans := Std.HashSet.ofList (l.map Disk.key)
end Crown.Frame

namespace Crown.Frame
open List Col
open Class12 (D Row Rows Paint par par_perm Integral Exact roll roll_perm
  Motion Rotates Rotations on_set injective_on map_extends nodup_cons_parts
  row_sub allperm par_point par_map par_xor par_agree)
variable {d : Job} {F : Frame d} {u : F.Names} {P Q : Rows} {r s : Row} {n : Int}

namespace Net
variable {T : Net F} {i j : D}
variable {a b c : Ray}

noncomputable section
open Classical

variable {B : Bans} {l : List Disk}
def edgePattern (T : Net F) (a : Ray) := Pattern.edge (T.base a) a.2 (T.star a) (T.star a.rev)
def facePattern (T : Net F) (a b c : Ray) :=
  Pattern.face (T.base a) a.2 (T.star a) (T.star b) (T.star c)

structure Avoids (T : Net F) (B : Bans) : Prop where
  edge : ∀ a, T.ok a -> T.edgePattern a ∉ B
  face : ∀ a b c, T.Triple a b c -> T.facePattern a b c ∉ B

theorem in_bans {y : Pattern} : y ∈ bans l ↔ ∃ D ∈ l, D.key=y := by
  rw [bans,Std.HashSet.mem_ofList,contains_iff_mem,mem_map]

theorem Best.avoid (t : T.Best) (v : l.all (Disk.valid d)) : T.Avoids (bans l) := by
  rw [all_eq_true] at v
  constructor
  · intro a h k
    obtain ⟨D,m,e⟩ := in_bans.mp k
    cases D with
    | face => contradiction
    | edge i b u w x s =>
      simp only [edgePattern,Disk.key,Pattern.edge.injEq] at e
      obtain ⟨rfl,rfl,f,g⟩ := e
      exact forbid_pair h t f (by rw [across];exact g) (v _ m)
  · intro a b c g k
    obtain ⟨D,m,e⟩ := in_bans.mp k
    cases D with
    | edge => contradiction
    | face i z u w r s =>
      simp only [facePattern,Disk.key,Pattern.face.injEq] at e
      obtain ⟨rfl,rfl,f,l,p⟩ := e
      exact g.forbid_tri t f (by rw [g.color];exact l)
        (by rw [g.rotate.color,<-g.same,g.color,next_next];exact p) (v _ m)
end


end Net
end Crown.Frame
