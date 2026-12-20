import Crown.HighCases
/-! Identification of the reduced state at a long vertex. -/
namespace Crown.Frame
open List Col
open Class12 (D Row Rows Paint par par_perm Integral Exact roll roll_perm
  Motion Rotates Rotations on_set injective_on map_extends nodup_cons_parts
  row_sub allperm par_point par_map par_xor par_agree)
variable {F : Frame .C1} {u : F.Names} {P Q : Rows} {r s : Row} {n : Int}

namespace Net
variable {T : Net F} {i j : D}
variable {a b c : Ray}

noncomputable section
open Classical

open Crown.Frame.One


variable {L : Bans}

theorem right_bit (ha : T.ok a) (v : T.val a ≠ 4) :
    (T.val (T.spin a).rev==4) = ((!(T.val a.rev==4)) && (T.offer a).pair) := by
  apply Bool.eq_iff_iff.mpr
  by_cases y : T.val a.rev=4
  · simp [y,(nonfour_next ha y).2]
  simp [paired,plain,free,y,v,side]

theorem left_bit (ha : T.ok a) (v : T.val a ≠ 4) :
    (T.val (T.prev a).rev==4) = ((!(T.val a.rev==4)) && (T.offer a.rev).pair) := by
  apply Bool.eq_iff_iff.mpr
  by_cases y : T.val a.rev=4
  · have j := no_two ha.rev.spin ((spin_val ha.rev).trans y)
    have w := corner_mark ha.rev
    rw [Ray.rev_rev] at w
    simp [y,w,j]
  rw [<-prev_offer ha]
  simp [paired,plain,free,y,v,side,prev_val ha,spin_prev ha]

theorem gate_high (ha : T.ok a) (v : 12 ≤ T.val a) (L : Bans) :
    T.gate L a=highGate (catalog .C1) (T.base a) a.2 (T.val a.rev==4)
      (T.offer a.rev) (T.offer a) := by
  have h : T.val a≠4 := by omega
  have j : (T.place a).slot =
      ⟨T.base a,a.2,false,T.val a.rev==4,!(T.val a.rev==4) && (T.offer a.rev).pair,
        !(T.val a.rev==4) && (T.offer a).pair,T.offer a.rev,T.offer a⟩ := by
    change T.sock a=_
    rw [current ha,left_bit ha h,right_bit ha h];simp [h]
  have k : host (T.place a).i (T.place a).w=high (-3) := by
    simp only [place,host,high,cutStar,role,star_len,ite_eq_right (show ¬T.val a≤6 by omega),
      ite_eq_right (show ¬T.val a≤10 by omega)]
  simp only [gate,Place.gate,Place.who,show (T.place a).w.length=T.val a from star_len _ _,j,k]
  rw [ite_eq_right (show ¬(T.val a==8)=true by simp [show T.val a≠8 by omega])]
  rfl

theorem palettes (ha : T.ok a) (u : T.free a) :
    T.offer a.rev ∈ plainSide (T.base a) a.2 (T.offer a) ∧
    T.offer a ∈ plainSide (T.base a) a.2 (T.offer a.rev) := by
  have h := (triple ha).shade
  have v := palette_far (triple ha) u
  have y := palette_at ha u
  rw [h] at v y
  exact ⟨mem_filter.mpr ⟨v,free_apart ha u⟩,mem_filter.mpr
    ⟨y,by rw [apart_swap];exact free_apart ha u⟩⟩

theorem long_pair_data (ha : T.ok a) (v : T.val (T.spin a).rev=4) :
    T.offer a ∈ doubles (nextCol (!a.2) (T.base a)) ∧
    T.offer (T.spin a)=(T.offer a).flip (T.base a) := by
  have z := double_at ha (r:=T.home (T.side a)) (Or.inr (Or.inl rfl)) v
  rw [home_color ha.side,(triple ha).shade] at z
  refine ⟨z,?_⟩
  rw [offer_after ha v,offer_ahead ha v,flip_twin,mate_mate,twin_swap]
end


end Net
end Crown.Frame
