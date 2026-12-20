import Crown.Extend

/-! Reading off the perimeter without using any vertex names. -/
namespace Crown.Frame
open List

structure Clue where
  pos : Bool
  far : Col
  mark : Bool
  after : Ink
  prior : Ink
  deriving DecidableEq, Inhabited, Repr

structure Slice where
  col : Col
  pos : Bool
  mark : Bool
  labels : List Ink
  deriving DecidableEq, Inhabited, Repr

def Clue.stamp (s : Clue) : Stamp := (s.pos,s.after)
def Clue.piece (s : Clue) (l : List Ink) : Slice :=
  ⟨s.far,s.pos,s.mark,s.after::s.prior::l⟩

abbrev Clues := List Clue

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

open Tile Loop
variable {L M : List Bay} {m n₀ k i₀ j₀ : Nat} {K : List Stamp}

def clue (T : Net F) (a : Ray) : Clue :=
  ⟨a.2,T.base a.rev,T.val a.rev == 4,T.ink a,T.ink a.rev⟩

def clues (T : Net F) (a : Ray) : Clues := (T.ring a).map T.clue

def look (T : Net F) (w : Bay) : Slice :=
  ⟨T.base w.1,w.1.2,T.val w.1 == 4,(walk T.spin w.1 w.2).map T.ink⟩

@[simp] theorem look_length (T : Net F) (w : Bay) : (T.look w).labels.length=w.2 := by
  simp [look]

@[simp] theorem clues_len (T : Net F) (a : Ray) : (T.clues a).length=T.val a := by
  simp [clues,ring]

theorem look_two (ha : T.ok a) :
    T.look (T.tip a k,2)=(T.clue (T.ray a k)).piece [] := by
  have y := same_origin (ha.tip k) (ha.adv k).rev (tip_home ha k)
  have w := congrArg deg (tip_home ha k)
  simp only [look,walk,map_cons,map_nil,y,tip_spin ha,clue,Clue.piece,val,w]
  rw [tip,rim_snd,rim_ink (ha.adv k)]

theorem look_three (ha : T.ok a) (k : Nat) :
    T.look (T.tip a (k+1),3)=(T.clue (T.ray a (k+1))).piece [T.ink (T.tip a k).rev] := by
  have y := same_origin (ha.tip (k+1)) (ha.adv _).rev (tip_home ha _)
  have w := congrArg deg (tip_home ha (k+1))
  have z : T.spin (T.spin (T.tip a (k+1)))=(T.tip a k).rev := tip_two ha k
  simp only [look,walk,map_cons,map_nil,y,z,clue,Clue.piece,val,w]
  rw [tip,rim_snd,rim_ink (ha.adv (k+1)),rim_spin (ha.adv (k+1))]

theorem look_strip (ha : T.ok a) (k n : Nat) :
    (T.strip a k n).map T.look = ((walk T.spin (T.ray a k) n).map T.clue).map
      (fun p => p.piece []) := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    rw [strip_cons,map_cons,look_two ha,ih,walk.eq_2,map_cons,map_cons]
    rfl
end


end Net
end Crown.Frame
