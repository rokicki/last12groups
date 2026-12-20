import Five.Wheel
/-! Two-coordinate readings of a star. The lists reverse on reflection
and the marks reverse with a shift of one. -/
namespace Crown.Frame.Sight
open List Col
variable {α : Type} {u v : Nat} {c : Col} {s t : Tone}

def restar (i : Col) (h : Bool) (w : Star) : Star :=
  let t := w.map Dot.tone
  let m := w.map Dot.mark
  zipWith (fun q b => Dot.mk (dye i q) b) (if h then t else t.reverse)
    (if h then m else unroll m.reverse)

@[simp] theorem restar_nil (axis : Col) (h : Bool) : restar axis h [] = [] := by
  cases h <;> rfl

@[simp] theorem restar_len (axis : Col) (h : Bool) (w : Star) :
    (restar axis h w).length = w.length := by
  cases h <;> simp [restar]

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

def viewDot (T : Net F) (axis : Col) (dir : Bool) (a : Ray) :=
  Dot.mk (dye (inv axis) (T.viewTone dir a)) (T.val a.rev == 4)

def viewStar (T : Net F) (axis : Col) (dir : Bool) (a : Ray) :=
  (T.course dir a).map (T.viewDot axis dir)

@[simp] theorem view_len (T : Net F) (axis : Col) (dir : Bool) (a : Ray) :
    (T.viewStar axis dir a).length = T.val a := by simp [viewStar]

theorem course_rev_map (ha : T.ok a) :
    (T.course false a).map T.prev = (T.ring a).reverse := by
  change (unroll (T.ring a).reverse).map T.prev = _
  rw [← unroll_map,map_reverse,ring_prev_map ha,rev_unroll,roll_rev]

theorem restar_view (ha : T.ok a) (axis : Col) (dir : Bool) :
    restar (inv axis) dir (T.star a) = T.viewStar axis dir a := by
  have k : (T.star a).map Dot.tone = (T.ring a).map T.offer := by rw [star,map_map];rfl
  have j : (T.star a).map Dot.mark = (T.ring a).map (fun b => T.val b.rev == 4) := by
    rw [star,map_map];rfl
  unfold restar viewStar
  rw [k,j]
  cases dir
  · simp only [Bool.false_eq_true,↓reduceIte]
    have z : (map T.offer (T.ring a)).reverse = (T.course false a).map
        (T.viewTone false) := by
      rw [← map_reverse,← course_rev_map ha,map_map]
      exact map_inj_left.mpr fun b h => prev_offer (course_mem ha h).1
    rw [z,← map_reverse,unroll_map]
    change zipWith _ ((T.course false a).map _) ((T.course false a).map _) = _
    rw [zipWith_map,zipWith_self];rfl
  · simp only [↓reduceIte,zipWith_map,zipWith_self];rfl

theorem view_shift (ha : T.ok a) (axis : Col) (dir : Bool) :
    T.viewStar axis dir (T.sweep dir a) = roll (T.viewStar axis dir a) := by
  rw [viewStar,course_sweep ha,viewStar,Class12.roll_map]

theorem course_backward (ha : T.ok a) (dir : Bool) :
    T.course dir (T.sweep (!dir) a) = unroll (T.course dir a) := by
  have h := course_sweep (ha.sweep (!dir)) dir
  rw [show T.sweep dir (T.sweep (!dir) a) = a by simpa using sweep_back ha (!dir)] at h
  rw [h,roll_rev]

theorem view_backward (ha : T.ok a) (axis : Col) (dir : Bool) :
    T.viewStar axis dir (T.sweep (!dir) a) = unroll (T.viewStar axis dir a) := by
  rw [viewStar,course_backward ha,viewStar,unroll_map]

theorem view_now (ha : T.ok a) (axis : Col) (dir : Bool) :
    Star.now (T.viewStar axis dir a) = dye (inv axis) (T.viewTone dir a) :=
  congrArg Dot.tone (course_head ha _ _)

theorem view_flag (ha : T.ok a) (axis : Col) (dir : Bool) :
    Star.flag (T.viewStar axis dir a) = (T.val a.rev == 4) :=
  congrArg Dot.mark (course_head ha _ _)

theorem view_was (ha : T.ok a) (axis : Col) (dir : Bool) :
    Star.was (T.viewStar axis dir a) = dye (inv axis) (T.viewTone dir a.rev) := by
  rw [Star.was,← view_backward ha,view_now (ha.sweep _),viewTone_before ha]

theorem wheel_good {β} {tone : β → Tone} {f : Ray → β} {extra : Nat → Bool → β → List Fact}
    {m : Chamber T} {u : Nat} {i : Col}
    (ha : T.ok a) (l : (T.world axis).locate m u = ha.front sense)
    (q : T.base a = Sight.rot axis i)
    (color : ∀ r ∈ T.course sense a, tone (f r) = dye (inv axis) (T.viewTone sense r))
    (more : ∀ r ∈ T.course sense a, ∀ (hr : T.ok r) n, (T.world axis).locate m n = hr.front sense →
      Truth (T.world axis) m (extra n r.2 (f r))) :
    Truth (T.world axis) m (wheel i tone extra u u a.2 ((T.course sense a).map f)) := by
  obtain ⟨L,k⟩ := course_start ha sense
  have b := course_closes ha sense
  rw [k] at b color more ⊢
  exact wheel_aux ha ha l l q color more b

end


end Net
end Crown.Frame
