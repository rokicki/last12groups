import Crown.Sketch
/-! Numeric update at a marked rim position. -/
namespace Crown.Frame
open List Col
open Class12 (D Row Rows Paint par par_perm Integral Exact roll roll_perm
  Motion Rotates Rotations on_set injective_on map_extends nodup_cons_parts
  row_sub allperm par_point par_map par_xor par_agree)
variable {d : Job} {F : Frame d} {u : F.Names} {P Q : Rows} {r s : Row} {n : Int}

def pivot {α : Type} (n : Nat) (L : List α) := L.drop n ++ L.take n

theorem map_pivot {α β : Type} (n : Nat) (f : α -> β) (L : List α) :
    (pivot n L).map f = pivot n (L.map f) := by simp [pivot]

def Slice.front (p : Slice) (s : Ink) : Slice :=
  ⟨p.col,!p.pos,p.mark,s::p.labels⟩
def Slice.back (p : Slice) (s : Ink) : Slice :=
  ⟨p.col,p.pos,p.mark,p.labels ++ [s]⟩

def Sketch.two (U : Sketch) (p q r : Slice) (L : List Slice) (s t : Ink) : Sketch :=
  let x := mate q.col s
  let y := mate q.col t
  let b : Slice := ⟨nextCol (!q.pos) q.col,!q.pos,false,[y,x]⟩
  ⟨p.front x :: b :: r.back y :: L,4::U.core,(!q.pos,y)::(q.pos,x)::U.bills⟩

def Sketch.three (U : Sketch) (p q r : Slice) (L : List Slice) (t : Ink) : Sketch :=
  let y := mate q.col t
  ⟨p.front y :: r.back y :: L,4::U.core,(!q.pos,y)::U.bills⟩

def Sketch.addOn (U : Sketch) (R : List Slice) : Option Sketch := do
  let p::q::r::L := R | none
  guard q.mark
  match q.labels with
  | [s,t] => some (U.two p q r L s t)
  | [_,t,_] => some (U.three p q r L t)
  | _ => none

def Sketch.more (U : Sketch) (i : Nat) : Option Sketch :=
  U.addOn (pivot i U.rim)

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

variable {U V : Sketch} {I : List Ray}

theorem look_back (T : Net F) (a : Ray) (m : Nat) :
    T.look (a,m+1) = (T.look (a,m)).back (T.ink (T.ray a m)) := by
  simp only [look,walk_add _ _ m 1,map_append,Slice.back]
  rfl

theorem look_front (hc : T.ok c) (m : Nat) :
    T.look (T.rimRay c.rev,m+1) = (T.look (c,m)).front (T.ink c.rev) := by
  have p : T.home (T.rimRay c.rev) = T.home c :=
    (next_vertex hc.rev).trans (congrArg T.home (Ray.rev_rev c))
  rw [look,look,Slice.front]
  simp only [walk,map_cons,rim_spin hc.rev,Ray.rev_rev,rim_snd,Ray.rev_snd,p,val,
    same_origin hc.rev.rim hc p,rim_ink hc.rev]

theorem look_extra (ha : T.ok a) (v : T.val a=4) :
    T.look (T.rimRay (T.ray a 3),2) =
      ⟨nextCol (!a.2) (T.base a),!a.2,false,
        [mate (T.base a) (T.ink (T.spin a)),mate (T.base a) (T.ink a)]⟩ := by
  have z := no_two (ha.adv 3) (by rw [val,ha.loc];exact v)
  have h : (T.val (T.ray a 3).rev == 4) = false := by simp [z]
  change T.look (T.tip a 3,2)=_
  rw [look_two ha,Clue.piece,clue,h,across]
  have k := same_origin (ha.adv 3) ha (ha.loc 3)
  rw [k]
  have u : T.ray a 3 = T.spin (T.spin (T.spin a)) := rfl
  rw [u,across_ink ha.spin.spin,opposite ha v,opposite ha.spin ((spin_val ha).trans v),
    spin_base ha,spin_snd,spin_snd,spin_snd,Bool.not_not]
  cases a.2 <;> rfl
end


end Net
end Crown.Frame
