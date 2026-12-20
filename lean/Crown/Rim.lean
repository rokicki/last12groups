import Crown.Outer
/-! The full sectors at the two outer positions of a rectangle. -/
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


theorem central.both (p : T.central a) (ha : T.ok a) : T.border (T.entryRay a) :=
  (p.far ha).move (e2_triple ha).rotate.neighbor

theorem inner.across (k : T.inner a) (ha : T.ok a) : T.border (T.rightRay a) :=
  (k.left ha).move (outer_triple ha).rotate.neighbor

theorem visitor_mark {f : Ray} (v : T.val f=4) : T.visitor f.rev := by
  rw [visitor,Ray.rev_rev,v];rfl
theorem border_mark {f : Ray} (v : T.val f=4) : ¬T.border f.rev := by
  rw [border,Ray.rev_rev]; exact fun u => u.1 v

theorem inner.eligible_left (k : T.inner a) (ha : T.ok a) : T.Eligible (T.entryRay a) := by
  have e := e2_triple ha
  have g := outer_triple ha
  have m := k.1.both ha
  have q := k.1.e2_val ha
  have w : T.val (T.leftRay a).rev≠4 := by
    rw [g.rotate.rotate.edge_val,val,outer_home ha]; exact (k.1.1.1.1)
  constructor
  · exact ⟨(k.1.near ha).1,m.1⟩
  · exact m
  · rw [e.spoke];exact border_mark q
  · rw [e.spoke,rect_left ha k.2];exact k.2.left_hidden ha
  · rw [e.spoke,rect_left ha k.2,g.toward,border,Ray.rev_rev];exact k.right ha
  · have t := (k.right ha).1
    have x := m.1
    have l : T.offer (T.leftRay a)=.one .o :=
      g.rotate.rotate.offer.symm.trans (k.2.zero ha)
    have y : T.offer (T.e2 a).rev=One.same (T.base (T.entryRay a)) :=
      (offer_across ha.e1).trans (k.1.e1_offer ha)
    simp only [shape,e.spoke,rect_left ha k.2,g.toward,Ray.rev_rev,e.offer,
      k.1.e2_zero ha,y,l,q,beq_self_eq_true,↓reduceIte,
      show (T.val (T.leftRay a).rev==4)=false by simp [w]]
    simp [t,x]
  · rw [e.spoke];exact visitor_mark q
  · rw [e.spoke,rect_left ha k.2];exact k.left_view ha

theorem Triple.eligible_right (g : T.Triple a b c) (k : T.inner a) : T.Eligible (T.rightRay a) := by
  have ha := g.first
  have h := outer_triple ha
  have z := g.rotate.rotate.center_turn.mp k.1
  have p := g.rect_right k.1
  have r := g.rect_exit
  have y := k.across ha
  have v := z.e3_val g.last
  have m := k.2.plain_outer ha
  constructor
  · exact ⟨(k.right ha).1,y.1⟩
  · exact y
  · rw [h.spoke,border,Ray.rev_rev];exact k.2.right_hidden ha
  · rw [h.spoke,p];exact border_mark v
  · rw [h.spoke,p,r,border,Ray.rev_rev];exact z.near g.last
  · have q : T.offer (T.outerZero a).rev=One.same (T.base (T.rightRay a)) := by
      have n : T.offer (T.e3 c)=T.offer (T.outerZero a).rev := by
        rw [<-offer_across ha.outerZero.rev,p,Ray.rev_rev]
      rw [<-n,z.e3_offer g.last,<-p,spin_base ha.outerZero.rev]
      exact congrArg One.same (same_origin ha.outerZero.rev ha.rightRay h.neighbor)
    have u : T.offer (T.e3 c).rev=zeroPair :=
      (offer_across g.last.e2).trans (z.e2_zero g.last)
    have d := (z.near g.last).1
    have x := y.1
    simp only [shape,h.spoke,p,r,Ray.rev_rev,h.offer,k.2.zero ha,q,u,v,beq_self_eq_true,
      ↓reduceIte,show (T.val (T.outerZero a)==4)=false by simp [m.1.1]]
    simp [x,d]
  · rw [h.spoke];exact k.right_view ha
  · rw [h.spoke,p];exact visitor_mark v
end


end Net
end Crown.Frame
