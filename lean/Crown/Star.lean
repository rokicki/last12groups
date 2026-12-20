import Crown.Paint
/-! Every actual marked star is the drawing of its concrete clues. -/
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

theorem offer_ahead (ha : T.ok a) (v : T.val (T.spin a).rev=4) :
    T.offer a = twin (T.ink a) (mate (T.base a) (T.ink (T.spin a))) := by
  rw [<-offer_across ha,offer_here ha.spin.rev v,Ray.rev_rev,spin_base ha,across_ink ha]

theorem dot_at (ha : T.ok a) :
    Clue.dot (T.base a) (T.val a==4) (T.clue a) (T.clue (T.spin a)) = T.dot a := by
  by_cases v : T.val a=4
  · simp [dot,Clue.dot,clue,v,offer_here ha v]
  by_cases h : T.val a.rev=4
  · simp [dot,Clue.dot,clue,v,h,offer_there ha h]
  by_cases w : T.val (T.spin a).rev=4
  · simp [dot,Clue.dot,clue,v,h,w,offer_ahead ha w]
  have p : T.plain a := ⟨⟨v,h⟩,w⟩
  simp [dot,Clue.dot,clue,v,h,w,offer_plain p]

theorem draw_star (ha : T.ok a) : Clues.draw (T.base a) (T.clues a) = T.star a := by
  rw [clues,draw_map (closes ha),ring_len,star]
  apply map_congr_left
  intro b h
  obtain ⟨hb,y⟩ := on_ring ha h
  rw [<-same_origin hb ha y,<-show T.val b=T.val a from congrArg deg y,dot_at hb]

theorem ring_head (ha : T.ok a) {α : Type} [Inhabited α] (f : Ray -> α) :
    ((T.ring a).map f).headD default = f a := by
  have k := ha.size
  rw [ring]
  cases t : T.val a with
  | zero => omega
  | succ => rfl

theorem ring_all {p : Ray -> Prop} (ha : T.ok a) :
    (∀ b ∈ T.ring a, p b) ↔ (∀ b, T.ok b -> T.home b=T.home a -> p b) :=
  ⟨fun t b hb y => t b ((member ha hb).mpr y),fun t b m => t b (on_ring ha m).1 (on_ring ha m).2⟩

theorem direct_iff (ha : T.ok a) {f : Ray -> Clue} :
    Clues.direct (T.base a) a.2 ((T.ring a).map f) ↔
    (f a).pos=a.2 ∧ ∀ b ∈ T.ring a, (f b).far = nextCol (f b).pos (T.base a) ∧
      (f (T.spin b)).pos = !(f b).pos ∧ (f (T.spin b)).prior = (f b).after := by
  rw [Clues.direct,ring_head ha,Bool.and_eq_true,beq_iff_eq,circuit_iff,round_map,
    round_near (closes ha)]
  simp only [follows,Bool.and_eq_true,beq_iff_eq,and_assoc]

theorem direct_clues (ha : T.ok a) : Clues.direct (T.base a) a.2 (T.clues a) := by
  apply (direct_iff ha).mpr
  refine ⟨rfl,fun b m => ?_⟩
  obtain ⟨hb,y⟩ := on_ring ha m
  rw [<-same_origin hb ha y]
  exact ⟨T.across b,rfl,across_ink hb⟩
end


end Net
end Crown.Frame
