import Five.Key
import Crown.Window
/-! Read one endpoint and its degree flag. -/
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

open Sight
variable {i0 : Col}
variable {sense : Bool} {axis : Col}

def viewEnd (T : Net F) (axis : Col) (dir : Bool) (a : Ray) : Wing :=
  ⟨if T.val a ≤ 6 then T.viewStar axis dir a else [],10 ≤ T.val a⟩

theorem viewEnd_four (T : Net F) (axis : Col) (dir : Bool) (a : Ray) :
    (T.viewEnd axis dir a).four = (T.val a == 4) := by
  simp only [Wing.four,viewEnd]
  split
  · rw [view_len]
  next h => simp [show T.val a ≠ 4 by omega]

theorem viewEnd_high (ha : T.ok a) (axis : Col) (dir : Bool) :
    (T.viewEnd axis dir a).high = decide (8 ≤ T.val a) := by
  have w := ha.size
  have even : T.val a % 2 = 0 := by unfold val deg; omega
  simp only [Wing.high,viewEnd]
  split
  · have ne : T.viewStar axis dir a ≠ [] := by
      intro e; have l := T.view_len axis dir a; rw [e,length_nil] at l; omega
    simp [ne,show ¬ 8 ≤ T.val a by omega]
  · simp [show 8 ≤ T.val a by omega]

theorem viewEnd_lean (ha : T.ok a) :
    (T.viewEnd axis sense a).star = restar (inv axis) sense (T.thin a) := by
  unfold viewEnd thin
  split
  · exact (restar_view ha axis sense).symm
  · exact (restar_nil _ _).symm

theorem viewEnd_restore (ha : T.ok a) :
    restar axis sense (T.viewEnd axis sense a).star = T.thin a := by
  unfold viewEnd thin
  split
  · exact restore_view ha _ _
  · exact restar_nil _ _

theorem viewEnd_mirror (ha : T.ok a) (axis : Col) (dir : Bool) :
    (T.viewEnd axis dir a).mirror = T.viewEnd axis (!dir) a := by
  simp only [viewEnd,Wing.mirror]
  split
  · rw [mirror_view ha]
  · rfl

theorem viewEnd_tint (T : Net F) (axis i : Col) (dir : Bool) (a : Ray) :
    (T.viewEnd (Sight.rot axis i) dir a).tint i = T.viewEnd axis dir a := by
  simp only [viewEnd,Wing.tint]
  split
  · rw [tint_view]
  · rfl

theorem viewEnd_next (ha : T.ok a) (axis : Col) (dir : Bool) :
    (T.viewEnd axis dir a).next = T.viewEnd axis dir (T.sweep dir a) := by
  simp only [viewEnd,Wing.next,sweep_val ha]
  split
  · rw [view_shift ha]
  · rfl

theorem viewEnd_prev (ha : T.ok a) (axis : Col) (dir : Bool) :
    (T.viewEnd axis dir a).prev = T.viewEnd axis dir (T.sweep (!dir) a) := by
  simp only [viewEnd,Wing.prev,sweep_val ha]
  split
  · rw [view_backward ha]
  · rfl

def viewOuter (T : Net F) (dir : Bool) (a : Ray) :=
  if dir then T.outer a else T.outer (T.prev a)

def shade (T : Net F) (axis : Col) (dir : Bool) (a : Ray) : Option Tone :=
  if T.val a=4 ∧ 8 ≤ T.val a.rev then some (dye (inv axis) (T.viewOuter dir a))
  else if T.val a.rev=4 ∧ 8 ≤ T.val a then some (dye (inv axis) (T.viewOuter (!dir) a.rev))
  else none

theorem shade_rev (T : Net F) (axis : Col) (dir : Bool) (a : Ray) :
    T.shade axis dir a.rev = T.shade axis (!dir) a := by
  simp only [shade,Ray.rev_rev,Bool.not_not]
  split <;> split <;> first | rfl | omega

theorem shade_tint (T : Net F) (axis i : Col) (dir : Bool) (a : Ray) :
    (T.shade (Sight.rot axis i) dir a).map (dye i) = T.shade axis dir a := by
  unfold shade
  split
  · simp [dye_shift]
  · split <;> simp [dye_shift]

end


end Net
end Crown.Frame
