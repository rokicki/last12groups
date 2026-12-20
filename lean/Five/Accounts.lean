import Five.Address

/-! Identify the three tickets at each position. -/
namespace Crown.Frame
open List Col
open Class12 (D Row Rows Paint par par_perm Integral Exact roll roll_perm
  Motion Rotates Rotations on_set injective_on map_extends nodup_cons_parts
  row_sub allperm par_point par_map par_xor par_agree)

namespace Net
variable {T : Net five} {i j : D}
variable {a b c : Ray}

noncomputable section
open Classical

open Sight
variable {i0 : Col}
variable {sense : Bool} {axis : Col}

variable {k : Nat} {w : List Nat}

variable {i : Col} {h : Bool} {B : Bans}

variable {C : Registry} {H : Hub} {v u0 : Reader} {l : List Reader} {j : Nat}
variable {A : Layout T C} {p u : Pin} {o : Parcel}


variable {S : Stock} {P : Fees} {f : Bool} {x : Clip}

def elbow (T : Net five) (C : Registry) (a : Ray) :=
  knot (T.ticket C.D a) (T.ticket C.D (T.spin a))

def pocket (T : Net five) (C : Registry) (a : Ray) :=
  slotEntry (T.ticket C.D (T.prev a)) (T.ticket C.D a) (T.ticket C.D (T.spin a))

theorem Coded.signs {D : Sight.Book Key} (q : T.Coded D) (ha : T.ok a) :
    T.ticket D a < 0 ↔ a.2=false := by
  have := q.pos ha
  unfold ticket signed;cases a.2 <;> simp <;> omega

theorem knot_flip (t : T.Ready C) (ha : T.ok a) (hb : T.ok b) (e : b.2 = !a.2) :
    knot (T.ticket C.D b) (T.ticket C.D a) = knot (T.ticket C.D a) (T.ticket C.D b) := by
  simp only [knot,t.coded.signs ha,t.coded.signs hb,e]
  cases a.2 <;> rfl

theorem turn_val (ha : T.ok a) (dir : Bool) : T.val (T.turnRay dir a) = T.val a := by
  unfold turnRay;split
  · exact prev_val ha
  · rfl

theorem turn_elbow (t : T.Ready C) (ha : T.ok a) (dir : Bool) :
    knot (T.ticket C.D (T.sweep (!dir) a)) (T.ticket C.D a) =
      T.elbow C (T.turnRay dir a) := by
  cases dir
  · exact knot_flip t ha ha.spin rfl
  · change _ = knot (T.ticket C.D (T.prev a)) (T.ticket C.D (T.spin (T.prev a)))
    rw [spin_prev ha];rfl

theorem turn_pocket (T : Net five) (C : Registry) (a : Ray) (dir : Bool) :
    slotEntry (T.ticket C.D (T.sweep (!dir) a)) (T.ticket C.D a)
      (T.ticket C.D (T.sweep dir a)) = T.pocket C a := by
  cases dir
  · simp only [slotEntry,pocket,pairKey,sweep,Bool.not_false,↓reduceIte]
    rw [Nat.min_comm,Nat.max_comm];rfl
  · rfl

namespace Fits

theorem width (h : T.Fits l p) (C : Registry) :
    (T.bundle C l).width p = T.val (peek l p.1).1 := by
  rw [Bundle.width,bundle,stripsOf,peek_map _ h.1,strip_size]

theorem past (h : T.Fits l p) (C : Registry) : T.Fits l ((T.bundle C l).past p) := by
  rw [Bundle.past,h.width]
  exact ⟨h.1,prevN_lt h.2⟩

theorem future (h : T.Fits l p) (C : Registry) : T.Fits l ((T.bundle C l).future p) := by
  rw [Bundle.future,h.width]
  exact ⟨h.1,nextN_lt h.2⟩

theorem back (h : T.Fits l p) (q : T.Batch C l) (t : T.Ready C) :
    T.pointed l ((T.bundle C l).past p) =
      T.sweep (!(peek l p.1).2) (T.pointed l p) := by
  rw [Bundle.past,h.width]
  exact pace_prev (q.listed t (peek_mem h.1)).ok _ h.2

theorem on (h : T.Fits l p) (q : T.Batch C l) (t : T.Ready C) :
    T.pointed l ((T.bundle C l).future p) =
      T.sweep (peek l p.1).2 (T.pointed l p) := by
  rw [Bundle.future,h.width]
  exact pace_next (q.listed t (peek_mem h.1)).ok _ h.2

theorem code (h : T.Fits l p) (q : T.Batch C l) (t : T.Ready C) :
    (T.bundle C l).w p = T.ticket C.D (T.pointed l p) := h.read q t

theorem angle (h : T.Fits l p) (q : T.Batch C l) (t : T.Ready C) :
    (T.bundle C l).angle p = T.elbow C (T.spot true l p) := by
  rw [Bundle.angle,Bundle.leftCode,h.code q t,(h.past C).code q t,h.back q t]
  exact turn_elbow t (h.ok q t) _

theorem slot (h : T.Fits l p) (q : T.Batch C l) (t : T.Ready C) :
    slotEntry ((T.bundle C l).leftCode p) ((T.bundle C l).w p) ((T.bundle C l).rightCode p) =
      T.pocket C (T.pointed l p) := by
  rw [Bundle.leftCode,Bundle.rightCode,h.code q t,(h.past C).code q t,(h.future C).code q t,
    h.back q t,h.on q t,turn_pocket]

end Fits

namespace Ride
theorem wrist (r : T.Ride C v j) (t : T.Ready C) (h : k < T.val v.1) :
    knot ((T.trip C v j).left k).code ((T.trip C v j).word k) =
      T.elbow C (T.turnRay v.2 (T.positioned v k)) := by
  rw [Sight.Loop.left,Sight.Loop.word,code,code]
  change knot (T.ticket C.D (T.pace v.2 v.1 (prevN (T.val v.1) k))) _ = _
  rw [pace_prev r.ok _ h]
  exact turn_elbow t (r.ok.pace _ _) _

theorem pocket (r : T.Ride C v j) (h : k < T.val v.1) :
    slotEntry ((T.trip C v j).left k).code ((T.trip C v j).word k)
      ((T.trip C v j).right k).code = T.pocket C (T.positioned v k) := by
  rw [Sight.Loop.left,Sight.Loop.word,Sight.Loop.right,code,code,code]
  change slotEntry (T.ticket C.D (T.pace v.2 v.1 (prevN (T.val v.1) k))) _
    (T.ticket C.D (T.pace v.2 v.1 (nextN (T.val v.1) k))) = _
  rw [pace_prev r.ok _ h,pace_next r.ok _ h]
  exact turn_pocket T C _ _
end Ride

end


end Net
end Crown.Frame
