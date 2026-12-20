import Five.Hubs

/-! Every selected rectangle belongs to a group. -/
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


variable {H J : Hub} {m : Catalog}

theorem rect_covered (ha : T.ok a) (e : a.2=true) (h : T.role sense a ≠ 0) :
    ∃ H, T.IsHub H ∧ a ∈ T.rects H := by
  obtain ⟨p,k⟩ := role_cases ha e h
  rcases k with ⟨q,v⟩|⟨q,v⟩|⟨q,r⟩
  · exact ⟨⟨a,sense,false⟩,⟨p,q,by simp,fun _ => v,by simp⟩,mem_cons_self⟩
  · refine ⟨⟨T.trailEnd sense a,sense,false⟩,⟨q,?_,by simp,?_,by simp⟩,?_⟩
    · change T.Rect5 sense (T.lead sense (T.trailEnd sense a))
      rw [lead_trail ha];exact p
    · intro _
      change 8 ≤ T.val (T.trailEnd sense (T.trailEnd sense a))
      rw [trail_trail ha];exact v
    · simp [rects,second,lead_trail ha]
  · cases c : T.base a with
    | x => exact ⟨⟨a,sense,true⟩,⟨p,q,fun _ => r,by simp,fun _ => c⟩,mem_cons_self⟩
    | y =>
      refine ⟨⟨T.trailEnd sense a,sense,true⟩,⟨r,?_,?_,by simp,?_⟩,?_⟩ <;>
        simp only [second,thirdAt,rects,lead_trail ha,trail_trail ha,trail_col ha,c,e,
          ↓reduceIte,mem_cons]
      · exact p
      · exact fun _ => q
      · exact fun _ => rfl
      · simp
    | z =>
      refine ⟨⟨T.lead sense a,sense,true⟩,⟨q,?_,?_,by simp,?_⟩,?_⟩ <;>
        simp only [second,thirdAt,rects,lead_lead ha,trail_lead ha,lead_col ha,c,e,
          ↓reduceIte,mem_cons]
      · exact r
      · exact fun _ => p
      · exact fun _ => rfl
      · simp

theorem spans_subset (T : Net F) (H : Hub) : T.spans H ⊆ T.rects H := by
  unfold spans
  split
  · exact fun _ h => h
  next e => simp [rects,e]

theorem IsHub.braced (p : T.IsHub H) (c : listTest m) (k : braceTest m)
    (u : a ∈ T.spans H) : T.SmallE (!H.dir) (T.brace H.dir a) :=
  Rect5.braced (p.rect (T.spans_subset H u)) c k

theorem same_brace {dir : Bool} (p : T.Rect5 sense a) (q : T.SmallE (!sense) (T.brace sense a))
    (r : T.Rect5 dir b) (s : T.SmallE (!dir) (T.brace dir b))
    (e : T.home (T.brace sense a) = T.home (T.brace dir b)) : a=b := by
  obtain ⟨j,f⟩ := q.unique s rigid_little e
  have y : sense = dir := by simpa only [Bool.not_not] using congrArg Bool.not f
  subst dir
  exact brace_inj p q r s j

theorem unlike {dir : Bool} (p : T.Rect5 sense a) (q : T.SmallE dir b) :
    T.home a ≠ T.home b := by
  intro e
  have k : T.val a = T.val b := congrArg deg e
  rw [rect_six p,little_four q] at k; contradiction

end


end Net
end Crown.Frame
