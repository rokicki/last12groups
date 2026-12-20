import Five.Turn

/-! A low neighbor in a specified shape can be recognized directly
in the coordinates of the center. -/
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

variable {W : Star}

theorem tilt_back (T : Net F) (a : Ray) (axis i : Col) (dir : Bool) :
    tint (inv i) (T.viewStar axis dir a) = T.viewStar (Sight.rot axis i) dir a := by
  have l : Sight.rot (Sight.rot axis i) (inv i) = axis := by
    cases axis <;> cases i <;> rfl
  have k := tint_view T a (Sight.rot axis i) (inv i) dir
  rwa [l] at k

theorem see_neighbor (a : Ray) (T : Net F) {axis i : Col} (h : T.base a = Sight.rot axis i)
    (dir : Bool) (k : W ≠ []) (v : W.length ≤ 6) (f : tint (inv i) (tint i W) = W) :
    (T.viewEnd axis dir a).star = tint i W ↔ T.viewStar (T.base a) dir a = W := by
  constructor
  · intro e
    have z : ¬(T.viewEnd axis dir a).high := by
      rw [Wing.high,e,List.isEmpty_iff]
      exact fun u => k (length_eq_zero_iff.mp ((tint_len _ _).symm.trans
        (length_eq_zero_iff.mpr u)))
    rw [viewEnd_full z] at e
    rw [h,← tilt_back,e,f]
  · intro e
    have l : T.val a ≤ 6 := by rw [← view_len T (T.base a) dir, e]; exact v
    rw [viewEnd,ite_eq_left l,← e,h,tint_view]

theorem left_kind (ha : T.ok a) (e : a.2=true) (dir : Bool) :
    (T.actualLow dir a).site.near = tint .y (roll brick) ↔ T.Rect5 dir (T.lead dir a) := by
  have f : T.base a.rev = Sight.rot (T.base a) .y := by rw [across,e];rfl
  have l := see_neighbor a.rev T f dir (W:=roll brick)
    (by decide) (by decide) (by decide)
  rw [actual_site ha,sitAt,l]
  have y : T.base (T.lead dir a) = T.base a.rev := sweep_base ha.rev _
  rw [← y,← lead_back ha dir,view_shift (ha.lead dir)]
  constructor
  · intro h
    exact ⟨ha.lead _,(lead_snd _ _ _).trans e,by
      simpa only [roll_rev] using congrArg unroll h⟩
  · intro h;rw [h.2.2]

theorem right_kind (ha : T.ok a) (e : a.2=true) (dir : Bool) :
    (T.actualLow dir a).shift.site.near = tint .z brick ↔ T.Rect5 dir (T.trailEnd dir a) := by
  rw [actual_shift ha,actual_site (ha.sweep _),sitAt,sweep_base ha,
    see_neighbor _ T (flank_base ha e dir) dir (by decide) (by decide) (by decide)]
  exact ⟨fun h => ⟨ha.trail _,(trail_snd _ _ _).trans e,h⟩,fun h => h.2.2⟩

theorem left_blank (ha : T.ok a) (dir : Bool) :
    (T.actualLow dir a).site.near.isEmpty ↔ 8 ≤ T.val (T.lead dir a) := by
  rw [actual_site ha,lead_val ha]
  exact (iff_of_eq (congrArg (· = true) (viewEnd_high ha.rev (T.base a) dir))).trans
    (iff_of_eq decide_eq_true_eq)

theorem right_blank (ha : T.ok a) (dir : Bool) :
    (T.actualLow dir a).shift.site.near.isEmpty ↔ 8 ≤ T.val (T.trailEnd dir a) := by
  rw [actual_shift ha,actual_site (ha.sweep _),trailEnd]
  exact (iff_of_eq (congrArg (· = true) (viewEnd_high (ha.sweep dir).rev
    (T.base (T.sweep dir a)) dir))).trans (iff_of_eq decide_eq_true_eq)

end


end Net
end Crown.Frame
