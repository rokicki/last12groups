import Five.Combined
/-! Changing coordinates on a record of a vertex, without moving
the anchor. -/
namespace Crown.Frame.Sight
open List Col
variable {α : Type} {u v : Nat} {c : Col} {s t : Tone}

open Class12 (roll)
def mirror (w : Star) : Star :=
  zipWith Dot.mk (w.map Dot.tone).reverse (unroll (w.map Dot.mark).reverse)

def tint (i : Col) (w : Star) : Star :=
  w.map (fun q => ⟨dye i q.tone,q.mark⟩)

theorem restar_true (i : Col) (w : Star) : restar i true w = tint i w := by
  simp only [restar,↓reduceIte,zipWith_map,zipWith_self,tint]

@[simp] theorem mirror_len (w : Star) : (mirror w).length = w.length := by
  simp [mirror]

@[simp] theorem tint_len (i : Col) (w : Star) : (tint i w).length = w.length := length_map _

def Rose.turn (i : Col) (p : Rose) : Rose := ⟨tint i p.center,p.near.map (tint i)⟩

theorem hue_shift (i j : Col) : rot i (inv (rot j i)) = inv j := by
  cases i <;> cases j <;> rfl

theorem dye_shift (i j : Col) (s : Tone) :
    dye i (dye (inv (rot j i)) s) = dye (inv j) s := by rw [dye_dye,hue_shift]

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

theorem course_flipped (T : Net F) (dir : Bool) (a : Ray) :
    T.course (!dir) a = unroll (T.course dir a).reverse := by
  cases dir
  · change T.ring a = unroll (unroll (T.ring a).reverse).reverse
    rw [rev_unroll,reverse_reverse,roll_rev]
  · rfl

theorem flipped_map (ha : T.ok a) (dir : Bool) :
    (T.course (!dir) a).map (T.sweep (!dir)) = (T.course dir a).reverse := by
  rw [course_closes ha,course_flipped,rev_roll]

theorem mirror_view (ha : T.ok a) (axis : Col) (dir : Bool) :
    mirror (T.viewStar axis dir a) = T.viewStar axis (!dir) a := by
  have eq : ((T.viewStar axis dir a).map Dot.tone).reverse =
      (T.course (!dir) a).map (fun b => (T.viewDot axis (!dir) b).tone) := by
    rw [viewStar,map_map,← map_reverse,← flipped_map ha,map_map]
    apply map_inj_left.mpr
    intro b h
    change dye _ (T.viewTone dir (T.sweep (!dir) b)) = dye _ (T.viewTone (!dir) b)
    rw [viewTone_before (course_mem ha h).1,viewTone_rev]
  rw [mirror,eq,viewStar,map_map,← map_reverse,unroll_map,← course_flipped,zipWith_map,zipWith_self]
  rfl

theorem tint_view (T : Net F) (a : Ray) (axis i : Col) (dir : Bool) :
    tint i (T.viewStar (Sight.rot axis i) dir a) = T.viewStar axis dir a := by
  rw [tint,viewStar,map_map,viewStar]
  exact map_inj_left.mpr fun b _ => by simp only [Function.comp_apply,viewDot,dye_shift]

theorem clear_dye (T : Net F) (a : Ray) : dye Col.x (T.offer a) = T.offer a := by
  have t (l s : Ink) : dye Col.x (twin l s) = twin l s := by rw [dye_twin,hue_x,hue_x]
  unfold offer withFour
  split <;> first | exact t _ _ | skip
  all_goals split <;> first | exact t _ _ | skip
  all_goals split <;> first | exact t _ _ | simp [dye]

theorem plain_view (T : Net F) (a : Ray) : T.viewStar .x true a = T.star a := by
  rw [viewStar,star]
  change (T.ring a).map _ = _
  apply map_inj_left.mpr
  intro b _
  change Dot.mk (dye Col.x (T.offer b)) _ = _
  rw [clear_dye];rfl

theorem restore_view (ha : T.ok a) (axis : Col) (dir : Bool) :
    restar axis dir (T.viewStar axis dir a) = T.star a := by
  have h := tint_view T a .x axis true
  rw [rot_x,plain_view] at h
  cases dir
  · have t := mirror_view ha axis false
    change mirror (T.viewStar axis false a) = T.viewStar axis true a at t
    rw [← t] at h
    unfold restar
    simp only [Bool.false_eq_true,↓reduceIte]
    simpa only [tint,mirror,map_zipWith] using h
  · rw [restar_true,h]

theorem Admits.turn {p : Rose} {i : Col}
    (e : T.Admits (Sight.rot axis i) sense a p) : T.Admits axis sense a (p.turn i) := by
  obtain ⟨k,f,g,m⟩ := e
  refine ⟨by rw [Rose.turn,k,tint_view],tint i ∘ f,by rw [Rose.turn,g,map_map],?_⟩
  intro b h
  rcases m b h with t|t
  · exact Or.inl (by rw [Function.comp_apply,t];rfl)
  · exact Or.inr (by rw [Function.comp_apply,t,tint_view])

end


end Net
end Crown.Frame
