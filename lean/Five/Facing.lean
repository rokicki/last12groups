import Five.Course
/-! The current and previous triangle in a directed reading.
At the far end of a spoke the same triangles occur in reverse order. -/
namespace Crown.Frame.Sight
open List Col
variable {α : Type} {u v : Nat} {c : Col} {s t : Tone}

def spoke (i : Col) (h : Bool) := if h then i else pred i
theorem spoke_far (i : Col) (h : Bool) :
    spoke (nextCol h i) (!h) = spoke i h := by cases h <;> cases i <;> rfl
theorem rot_spoke (axis i : Col) (h : Bool) :
    rot axis (spoke i h) = spoke (rot axis i) h := by
  cases h <;> simp [spoke]
theorem rot_next (axis i : Col) (h : Bool) :
    rot axis (nextCol h i) = nextCol h (rot axis i) := by
  cases h <;> simp [nextCol]

end Crown.Frame.Sight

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

def ok.front (ha : T.ok a) (sense : Bool) := if sense then ha.room else ha.rev.room

theorem front_side (ha : T.ok a) (dir : Bool) :
    (ha.sweep dir).rev.front dir = ha.front dir := by
  cases dir
  · change (ha.prev.rev.rev).room = ha.rev.room
    rw [show ha.prev.rev.rev.room = ha.prev.room by
      exact room_eq _ (by simp) (by simpa using ha.prev.member_room)]
    exact (room_side ha.rev.side).trans (room_side ha.rev)
  · exact room_side ha

theorem front_rev (ha : T.ok a) (dir : Bool) : ha.rev.front dir = ha.front (!dir) := by
  cases dir
  · change ha.rev.rev.room = ha.room
    exact room_eq _ (by simp) (by simpa using ha.member_room)
  · rfl

theorem front_step (ha : T.ok a) (dir : Bool) (i : Col) (axis : Col)
    (h : T.start a.1 = Sight.rot axis i) :
    (T.world axis).step (ha.front dir) i = ha.rev.front dir := by
  cases dir
  · exact world_step ha.rev h
  · exact world_step ha h

def viewTone (T : Net F) (sense : Bool) (a : Ray) := if sense then T.offer a else T.offer a.rev

theorem front_read (ha : T.ok a) (dir : Bool) (axis : Col) :
    (T.world axis).tone (ha.front dir) = dye (inv axis) (T.viewTone dir a) := by
  cases dir
  · exact world_tone ha.rev axis
  · exact world_tone ha axis

theorem viewTone_rev (T : Net F) (dir : Bool) (a : Ray) : T.viewTone dir a.rev = T.viewTone (!dir) a := by
  cases dir <;> simp [viewTone]

theorem viewTone_sweep (ha : T.ok a) (dir : Bool) :
    T.viewTone dir (T.sweep dir a).rev = T.viewTone dir a := by
  cases dir
  · simp [sweep,viewTone,prev_offer ha]
  · exact offer_across ha

theorem viewTone_before (ha : T.ok a) (dir : Bool) :
    T.viewTone dir (T.sweep (!dir) a) = T.viewTone dir a.rev := by
  have t := viewTone_sweep (ha.sweep (!dir)) dir
  rw [show T.sweep dir (T.sweep (!dir) a) = a from by
    simpa using sweep_back ha (!dir)] at t
  exact t.symm

theorem at_spoke (_ha : T.ok a) {axis i : Col} (e : T.base a = Sight.rot axis i) :
    T.start a.1 = Sight.rot axis (spoke i a.2) := by
  rw [start_ray,e,rot_spoke];rfl

theorem at_next (_ha : T.ok a) {axis i : Col} (e : T.base a = Sight.rot axis i) :
    T.base a.rev = Sight.rot axis (nextCol a.2 i) := by
  rw [across,e,rot_next];rfl

end


end Net
end Crown.Frame
