import Five.Reading

/-! The four-star completion uses the two labels on the spoke.
The finite calculation covers all readings and both senses. -/
namespace Crown.Frame.Sight
open List Col
variable {α : Type} {u v : Nat} {c : Col} {s t : Tone}

def fillFour (i : Col) (s t : Tone) : Star :=
  [⟨s,false⟩,⟨t.flip i,false⟩,⟨s.flip i,false⟩,⟨t,false⟩]

set_option maxHeartbeats 3000000 in
theorem fill_table (axis i : Col) (h dir : Bool) (w : Star)
    (e : w ∈ fourStars (rot axis i) h) :
    let y := restar (inv axis) dir w
    fillFour i (Star.now y) (Star.was y) = y := by
  have k : ∀ axis ∈ colors, ∀ i ∈ colors, ∀ h ∈ signs, ∀ dir ∈ signs,
      ∀ w ∈ fourStars (rot axis i) h,
      let y := restar (inv axis) dir w
      fillFour i (Star.now y) (Star.was y) = y := by decide +kernel
  exact k _ (in_colors _) _ (in_colors _) _ (in_signs _) _ (in_signs _) _ e

def bare (u : Nat) (i : Col) (h : Bool) (w : Star) :=
  wheel i Dot.tone (fun _ _ _ => []) u u h w

def forced (i : Col) (u : Nat) (h : Bool) (q : Dot × Dot) :=
  if q.2.mark then
    let j := nextCol h i
    bare (addr u (spoke i h)) j (!h) (fillFour j q.1.tone q.2.tone)
  else []

def fan (u : Nat) (i : Col) (h : Bool) (w : Star) :=
  wheel i (fun q : Dot × Dot => q.2.tone) (forced i) u u h ((unroll w).zip w)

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

variable {m : Chamber T} {u : Nat} {i : Col}

theorem fill_view (ha : T.ok a) (q : T.base a = Sight.rot axis i)
    (v : T.val a = 4) (dir : Bool) :
    fillFour i (dye (inv axis) (T.viewTone dir a)) (dye (inv axis) (T.viewTone dir a.rev))
      = T.viewStar axis dir a := by
  rw [← view_now ha,← view_was ha,← restar_view ha]
  exact fill_table _ _ _ _ _ (q ▸ star_four ha v)

theorem bare_true (ha : T.ok a) (l : (T.world axis).locate m u = ha.front sense)
    (q : T.base a = Sight.rot axis i) :
    Truth (T.world axis) m (bare u i a.2 (T.viewStar axis sense a)) :=
  wheel_good ha l q (fun _ _ => rfl) (fun _ _ _ _ _ => truth_nil _ _)

theorem rev_locate (ha : T.ok a) (l : (T.world axis).locate m u = ha.front sense)
    (q : T.base a = Sight.rot axis i) :
    (T.world axis).locate m (addr u (spoke i a.2)) = ha.rev.front sense := by
  rw [World.walk,l,front_step ha _ _ _ (at_spoke ha q)]

theorem forced_true (ha : T.ok a) (l : (T.world axis).locate m u = ha.front sense)
    (q : T.base a = Sight.rot axis i) :
    Truth (T.world axis) m (forced i u a.2
      (T.viewDot axis sense (T.sweep (!sense) a),T.viewDot axis sense a)) := by
  rw [forced]
  split
  next v =>
    have x : T.val a.rev = 4 := beq_iff_eq.mp v
    have k := at_next ha q
    have g := fill_view ha.rev k x sense
    rw [Ray.rev_rev] at g
    simp only [viewDot,viewTone_before ha,g]
    exact bare_true ha.rev (rev_locate ha l q) k
  · exact truth_nil _ _

theorem back_map (ha : T.ok a) (dir : Bool) :
    (T.course dir a).map (T.sweep (!dir)) = unroll (T.course dir a) := by
  have e : ((T.course dir a).map (T.sweep dir)).map (T.sweep (!dir)) = T.course dir a := by
    rw [map_map]
    exact ((map_inj_left (g:=id)).mpr
      (fun _ h => sweep_back (course_mem ha h).1 dir)).trans (map_id _)
  rw [course_closes ha,← Class12.roll_map] at e
  exact (roll_rev _).symm.trans (congrArg unroll e)

theorem fan_true (ha : T.ok a) (l : (T.world axis).locate m u = ha.front sense)
    (q : T.base a = Sight.rot axis i) :
    Truth (T.world axis) m (Sight.fan u i a.2 (T.viewStar axis sense a)) := by
  rw [Sight.fan,viewStar,unroll_map,← back_map ha,map_map,zip_eq_zipWith,zipWith_map,zipWith_self]
  refine wheel_good ha l q (fun _ _ => rfl) ?_
  intro r hr e n f
  exact forced_true e f ((same_origin e ha (course_mem ha hr).2).trans q)

end


end Net
end Crown.Frame
