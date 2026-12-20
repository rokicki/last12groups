import Crown.Tone
/-! At a spoke incident to a four each of the two lists is determined
by the two actual labels and the color at the non-four end. -/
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

theorem offer_side (ha : T.ok a) : T.offer (T.side a)=T.offer a := by
  by_cases h : T.plain a
  · rw [offer_plain h,offer_plain (h.side ha),side_ink ha]
  have y : ∃ r, T.Touch a r ∧ deg r=4 := by
    by_cases p : T.val a = 4
    · exact ⟨_,T.touch_at a,p⟩
    by_cases q : T.val a.rev=4
    · exact ⟨_,T.touch_far a,q⟩
    exact ⟨T.home (T.side a),Or.inr (Or.inl rfl),Classical.byContradiction
      (fun j => h ⟨⟨p,q⟩,j⟩)⟩
  obtain ⟨r,m,v⟩ := y
  rw [offer_at ha m v,offer_at ha.side ((touch_turn ha).mpr m) v]
  simp only [withFour,side_ink ha]

theorem offer_across (ha : T.ok a) : T.offer (T.spin a).rev = T.offer a := offer_side ha

theorem offer_here (ha : T.ok a) (v : T.val a = 4) :
    T.offer a=twin (T.ink a) (mate (T.base a.rev) (T.ink a.rev)) := by
  rw [offer_at ha (T.touch_at a) v,withFour,home_color ha]
  by_cases k : T.kind a
  · rw [ite_eq_left ((can_iff ha).mpr ⟨v,k⟩),show T.ink a.rev=_ from k,mate_mate]
  · rw [ite_eq_right (mt (fun h => ((can_iff ha).mp h).2) k),
      (either_kind ha v).mpr k,mate_mate]

theorem offer_there (ha : T.ok a) (v : T.val a.rev = 4) :
    T.offer a=twin (T.ink a) (mate (T.base a) (T.ink a.rev)) := by
  rw [offer_at ha (T.touch_far a) v,withFour,home_color ha.rev]
  by_cases k : T.kind a.rev
  · have t : T.ink a = mate (T.base a) (mate (T.base a.rev) (T.ink a.rev)) := by
      unfold kind at k; rwa [Ray.rev_rev] at k
    rw [ite_eq_left ((can_iff ha.rev).mpr ⟨v,k⟩),t,mate_comm (T.base a.rev),mate_mate]
  · have t := (either_kind ha.rev v).mpr k
    rw [Ray.rev_rev] at t
    rw [ite_eq_right (mt (fun h => ((can_iff ha.rev).mp h).2) k),t]

theorem offer_before (ha : T.ok a) (v : T.val a=4) :
    T.offer (T.spin a) = twin (T.ink (T.spin a)) (mate (T.base (T.spin a).rev) (T.ink a)) := by
  rw [offer_here ha.spin ((spin_val ha).trans v),across_ink ha]

theorem offer_after (ha : T.ok a) (v : T.val (T.spin a).rev=4) :
    T.offer (T.spin a) = twin (T.ink (T.spin a)) (mate (T.base a) (T.ink a)) := by
  rw [offer_there ha.spin v,across_ink ha,spin_base ha]

theorem offer_distinct (ha : T.ok a) (v : T.free a) (l : Ink) :
    (T.offer a).has l -> (T.offer a.rev).has l -> False := by
  rw [see ha,see ha.rev]
  exact disjoint ha v
end


end Net
end Crown.Frame
