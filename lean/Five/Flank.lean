import Five.Tie

/-! Express the three outside tones in either sense. -/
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


theorem prev_apex (ha : T.ok a) :
    T.val (T.prev a).rev = T.val (T.cap a) :=
  congrArg deg (triple ha.rev).rotate.neighbor

theorem flank_val (ha : T.ok a) : T.val (T.side a) = T.val (T.rimRay a).rev :=
  (congrArg deg (triple ha).rotate.neighbor).symm

theorem seen_three (ha : T.ok a) (t : T.Best) (dir : Bool) :
    tie (T.base a) (T.base a.rev) (nextCol (!a.2) (T.base a))
      (T.viewTone dir a) (T.viewOuter dir a) (T.viewTone dir (T.sweep dir a))
      (T.viewTone dir a.rev)
      (hit (T.val a) 6 + hit (T.val a.rev) 6 + hit (T.val (T.sweep dir a).rev) 6)
      (decide (10 ≤ T.val a) || decide (10 ≤ T.val a.rev) ||
        decide (10 ≤ T.val (T.sweep dir a).rev))
      (decide (8 ≤ T.val (T.sweep (!dir) a).rev)) := by
  cases dir
  · have g : T.Triple a.rev (T.rimRay a.rev) (T.side a.rev) := triple ha.rev
    have l := g.bound t
    have w := g.shade
    rw [Ray.rev_snd,Bool.not_not,show T.base a.rev = nextCol a.2 (T.base a) from T.across _,next_next] at w
    rw [← same_origin g.first.rev g.middle g.neighbor,
      ← g.edge_val,Ray.rev_rev,w,rev_side] at l
    rw [tie_swap,Int.add_comm (hit (T.val a) 6),Bool.or_comm (decide (10 ≤ T.val a))]
    have z : T.viewOuter false a = T.offer (T.side a.rev).rev := by
      rw [rev_side]
      simpa [sweep,viewTone] using opposite_outer ha.rev true
    simp only [sweep,Bool.not_false,Bool.false_eq_true,↓reduceIte,z,rev_side,viewTone,
      Ray.rev_rev,prev_apex ha]
    rw [cap,Ray.rev_rev] at l
    exact l
  · have g : T.Triple a (T.rimRay a) (T.side a) := triple ha
    have l := g.bound t
    rw [← same_origin g.first.rev g.middle g.neighbor,← g.edge_val,g.shade,rev_side] at l
    simp only [sweep,Bool.not_true,Bool.false_eq_true,↓reduceIte,prev_apex ha]
    exact l

theorem seen_local (ha : T.ok a) (e : a.2=true) (t : T.Best) (dir : Bool) :
    tie .x .y .z
      (dye (inv (T.base a)) (T.viewTone dir a))
      (dye (inv (T.base a)) (T.viewOuter dir a))
      (dye (inv (T.base a)) (T.viewTone dir (T.sweep dir a)))
      (dye (inv (T.base a)) (T.viewTone dir a.rev))
      (hit (T.val a) 6 + hit (T.val a.rev) 6 + hit (T.val (T.sweep dir a).rev) 6)
      (decide (10 ≤ T.val a) || decide (10 ≤ T.val a.rev) ||
        decide (10 ≤ T.val (T.sweep dir a).rev))
      (decide (8 ≤ T.val (T.sweep (!dir) a).rev)) := by
  have w := seen_three ha t dir
  rw [across,e] at w
  have k := tie_dye (T.base a) (succ (T.base a)) (pred (T.base a)) (inv (T.base a))
    (T.viewTone dir a) (T.viewOuter dir a) (T.viewTone dir (T.sweep dir a))
    (T.viewTone dir a.rev)
  have r : Sight.rot (inv (T.base a)) (T.base a) = .x := back_rot _ .x
  simp only [rot_succ,rot_pred,r,show succ .x = .y by rfl,show pred .x = .z by rfl] at k
  rw [k];exact w

end


end Net
end Crown.Frame
