import Five.Flank

/-! Checking a directed edge on each side. Use the outside tone
from an endpoint when available, otherwise from the third corner. -/
namespace Crown.Frame.Sight
open List Col
variable {α : Type} {u v : Nat} {c : Col} {s t : Tone}

open Class12 (roll)


def Edge.testSide (p : Edge) : Bool :=
  if p.r.high && (p.b.high || p.a.high) then true else
  let u := if p.b.high then Star.rightOut p.r.star else Star.leftOut p.b.star
  let v := if p.a.high then Star.was p.r.star else Star.rightOut p.a.star
  tie .x .y .z p.q u v p.p
    (Net.hit p.a.star.length 6 + Net.hit p.b.star.length 6 + Net.hit p.r.star.length 6)
    (p.a.heavy || p.b.heavy || p.r.heavy) p.l.high

def Edge.pass (p : Edge) := p.testSide && p.mirror.testSide

end Crown.Frame.Sight

namespace Crown.Frame
open List Col
open Class12 (D Row Rows Paint par par_perm Integral Exact roll roll_perm
  Motion Rotates Rotations on_set injective_on map_extends nodup_cons_parts
  row_sub allperm par_point par_map par_xor par_agree)
variable {F : Frame .C5} {u : F.Names} {P Q : Rows} {r s : Row} {n : Int}

namespace Net
variable {T : Net F} {i j : D}
variable {a b c : Ray}

noncomputable section
open Classical

open Sight
variable {i0 : Col}
variable {sense : Bool} {axis : Col}

variable {k : Nat} {w : List Nat}

variable {i : Col} {h : Bool} {B : Bans}


theorem viewEnd_full (f : ¬(T.viewEnd axis sense a).high) :
    (T.viewEnd axis sense a).star = T.viewStar axis sense a := by
  unfold Wing.high viewEnd at *
  split
  · rfl
  next h => simp [h] at f

theorem viewEnd_six (T : Net F) (axis : Col) (dir : Bool) (a : Ray) :
    hit (T.viewEnd axis dir a).star.length 6 = hit (T.val a) 6 := by
  simp only [viewEnd]
  split
  · rw [view_len]
  next h => simp [hit,show T.val a ≠ 6 by omega]

theorem flank_out (ha : T.ok a) (axis : Col) (dir : Bool) :
    Star.rightOut (T.viewStar axis dir (T.sweep dir a).rev) =
      dye (inv axis) (T.viewOuter dir a) := by
  rw [view_right (ha.sweep dir).rev,Ray.rev_rev,outer_before (ha.sweep dir),sweep_back ha]

theorem flank_was (ha : T.ok a) (axis : Col) (dir : Bool) :
    Star.was (T.viewStar axis dir (T.sweep dir a).rev) =
      dye (inv axis) (T.viewTone dir (T.sweep dir a)) := by
  rw [view_was (ha.sweep dir).rev,Ray.rev_rev]

theorem side_unblocked (ha : T.ok a) (e : a.2=true) (t : T.Best) (dir : Bool) :
    (T.edgeView (T.base a) dir a).testSide := by
  let col := T.base a
  have k := seen_local ha e t dir
  simp only [Sight.Edge.testSide,edgeView,viewEnd_six,viewEnd_high (ha.sweep (!dir)).rev]
  split
  · rfl
  next f =>
    have p : (if (T.viewEnd col dir a.rev).high then
        Star.rightOut (T.viewEnd col dir (T.sweep dir a).rev).star else
        Star.leftOut (T.viewEnd col dir a.rev).star) = dye (inv col) (T.viewOuter dir a) := by
      split
      next h =>
        have z : ¬(T.viewEnd col dir (T.sweep dir a).rev).high := fun u =>
          f ((Bool.and_eq_true _ _).mpr ⟨u,(Bool.or_eq_true _ _).mpr (Or.inl h)⟩)
        rw [viewEnd_full z,flank_out ha]
      next h => rw [viewEnd_full h,view_left ha.rev,Ray.rev_rev]
    have q : (if (T.viewEnd col dir a).high then
        Star.was (T.viewEnd col dir (T.sweep dir a).rev).star else
        Star.rightOut (T.viewEnd col dir a).star) =
        dye (inv col) (T.viewTone dir (T.sweep dir a)) := by
      split
      next h =>
        have z : ¬(T.viewEnd col dir (T.sweep dir a).rev).high := fun u =>
          f ((Bool.and_eq_true _ _).mpr ⟨u,(Bool.or_eq_true _ _).mpr (Or.inr h)⟩)
        rw [viewEnd_full z,flank_was ha]
      next h => rw [viewEnd_full h,view_right ha,opposite_outer ha]
    erw [p,q];exact k

theorem unblocked (ha : T.ok a) (t : T.Best) : (T.identifier a).pass := by
  have p : (oriented a).2=true := by cases h : a.2 <;> simp [oriented,h]
  have u := oriented_ok ha
  have z (dir) : (T.edgeView (T.base (oriented a)) dir (oriented a)).pass := by
    rw [Sight.Edge.pass,edge_mirror u]
    exact (Bool.and_eq_true _ _).mpr ⟨side_unblocked u p t _,side_unblocked u p t _⟩
  unfold identifier Sight.Edge.canon
  split
  · exact z _
  · rw [edge_mirror u];exact z _

end


end Net
end Crown.Frame
