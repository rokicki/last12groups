import Five.Rigid

/-! Rotate a face following the indicated ray in the chosen sense.
The starting ray of the next vertex points at the third vertex. -/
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


def lead (T : Net F) (dir : Bool) (a : Ray) := T.sweep (!dir) a.rev
def trailEnd (T : Net F) (dir : Bool) (a : Ray) := (T.sweep dir a).rev

theorem ok.lead (ha : T.ok a) (dir : Bool) : T.ok (T.lead dir a) := ha.rev.sweep _
theorem ok.trail (ha : T.ok a) (dir : Bool) : T.ok (T.trailEnd dir a) := (ha.sweep _).rev

theorem sweep_unback (ha : T.ok a) (dir : Bool) :
    T.sweep dir (T.sweep (!dir) a) = a := by simpa using sweep_back ha (!dir)

theorem lead_back (ha : T.ok a) (dir : Bool) :
    T.sweep dir (T.lead dir a) = a.rev := sweep_unback ha.rev dir

theorem lead_snd (T : Net F) (dir : Bool) (a : Ray) : (T.lead dir a).2=a.2 := by
  simp [lead]
theorem trail_snd (T : Net F) (dir : Bool) (a : Ray) : (T.trailEnd dir a).2=a.2 := by
  simp [trailEnd]
theorem lead_home (ha : T.ok a) (dir : Bool) :
    T.home (T.lead dir a) = T.home a.rev := sweep_home ha.rev _
theorem lead_val (ha : T.ok a) (dir : Bool) :
    T.val (T.lead dir a) = T.val a.rev := sweep_val ha.rev _
theorem lead_col (ha : T.ok a) (dir : Bool) :
    T.base (T.lead dir a) = nextCol a.2 (T.base a) :=
  (sweep_base ha.rev _).trans (T.across a)

theorem trail_col (ha : T.ok a) (dir : Bool) :
    T.base (T.trailEnd dir a) = nextCol (!a.2) (T.base a) := by
  rw [trailEnd,across,sweep_snd,sweep_base ha]
  rfl

theorem lead_lead (ha : T.ok a) (dir : Bool) :
    T.lead dir (T.lead dir a) = T.trailEnd dir a := by
  rw [lead,lead,over_flank ha.rev,Ray.rev_rev,Bool.not_not];rfl

theorem lead_trail (ha : T.ok a) (dir : Bool) :
    T.lead dir (T.trailEnd dir a) = a := by
  rw [lead,trailEnd,Ray.rev_rev,sweep_back ha]

theorem trail_lead (ha : T.ok a) (dir : Bool) :
    T.trailEnd dir (T.lead dir a) = a := by
  rw [trailEnd,lead_back ha,Ray.rev_rev]

theorem trail_trail (ha : T.ok a) (dir : Bool) :
    T.trailEnd dir (T.trailEnd dir a) = T.lead dir a := by
  rw [← lead_lead (ha.trail dir),lead_trail ha]

theorem lead_inj (ha : T.ok a) (hb : T.ok b) (e : T.lead sense a = T.lead sense b) :
    a=b := by rw [← trail_lead ha sense,e,trail_lead hb]

theorem front_eq (ha : T.ok a) (hb : T.ok b) (dir : Bool) (h : a=b) :
    ha.front dir = hb.front dir := by subst b;rfl

theorem front_lead (ha : T.ok a) (dir : Bool) :
    (ha.lead dir).front dir = ha.front dir := by
  have e := front_side (ha.lead dir) dir
  have f : (T.sweep dir (T.lead dir a)).rev = a := by rw [lead_back ha,Ray.rev_rev]
  exact e.symm.trans (front_eq _ _ dir f)

end


end Net
end Crown.Frame
