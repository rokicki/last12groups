import Crown.Receipts
/-! Each rectangular corner supplies two consecutive rim terms. A
high corner supplies the two end terms and the central price. -/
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


variable {B : Book} {E : Ends}

def via (B : Book) (u v w : Nat) (t : Int) :=
  B.joins (u,v) ∧ B.joins (v,w) ∧ B.extra (u,v)+B.extra (v,w)≤t+2*scale

theorem Triple.via_inner (g : T.Triple a b c) (k : T.inner a) (w : T.Funded B) :
    via B (T.patchKey a) (T.link (T.rightRay a)) (T.patchKey c) (T.patch B a) := by
  have ha := g.first
  have x := w.rim _ ha.entryRay (k.eligible_left ha)
  have y := w.rim _ ha.rightRay (g.eligible_right k)
  rw [k.enter ha] at x
  rw [g.leave k] at y
  refine ⟨x,y,?_⟩
  have z := g.inner_sum k B
  have h := k.left_cost ha B
  have j := g.right_cost k B
  rw [patch,g.2.1,extension,relief,ite_eq_left k,ite_eq_left k,credit,
    ite_eq_left (k.2.plain_outer ha),faceSum,(outer_triple ha).rim,(outer_triple ha).2.1]
  omega

theorem Triple.start_cost (g : T.Triple a b c) (p : T.central a) (w : T.Receipts B E)
    (q : T.Rect a) (h : T.qID b= -1) :
    E.start (T.patchKey a) ≤ T.dFee B (T.cap a)+T.dFee B (T.e3 a) := by
  have ha := g.first
  have u := (four_bill ha.e2 (p.e2_val ha) w.best w.four w.entries.pair).2.1
    (g.start_end p q h)
  rw [<-e3,p.e3_back ha] at u
  exact u

theorem Triple.stop_cost (g : T.Triple a b c) (p : T.central a) (w : T.Receipts B E)
    (q : T.qID a= -1) (h : T.Rect b) :
    E.stop (T.patchKey a) ≤ T.dFee B (T.e1 a)+T.dFee B (T.e2 a) := by
  have ha := g.first
  have u := (four_bill ha.e2 (p.e2_val ha) w.best w.four w.entries.pair).2.2
    (g.finish_end p q h)
  rw [show T.prev (T.e2 a)=T.e1 a from prev_spin ha.e1] at u
  exact u

theorem Triple.high_cost (g : T.Triple a b c) (k : T.central a) (w : T.Receipts B E)
    (h : T.qID a= -1) (r : T.Rect b) (s : T.Rect c) :
    E.start (T.patchKey c)+E.stop (T.patchKey a)+highFee ≤ T.patch B a+2*scale := by
  have u := g.stop_cost k w h r
  have v := g.rotate.rotate.start_cost (g.rotate.rotate.center_turn.mp k) w s h
  have z := (g.plain_bill w.best w.plain w.entries.plain k.1).1 k h
  have e : ¬T.inner a := fun x => (by decide : rectangleID≠ -1) (x.2.tag.symm.trans h)
  rw [patch,g.2.1,extension,relief,ite_eq_right e,ite_eq_right e]
  omega

theorem Triple.open_sum (g : T.Triple a b c) (k : T.central a) (w : T.Receipts B E)
    (h : T.qID a= -1) (r : T.Rect b) (s : T.Rect c) :
    0 ≤ T.patch B a+T.patch B b+T.patch B c := by
  have d := g.high_cost k w h r s
  obtain ⟨t,u,v⟩ := g.rotate.via_inner ⟨g.center_turn.mpr k,r⟩ w.entries
  obtain ⟨i,j,l⟩ := g.rotate.rotate.via_inner ⟨g.rotate.rotate.center_turn.mp k,s⟩ w.entries
  have y := open_bill w.rim i j t u
  omega

theorem Triple.patch_sum (g : T.Triple a b c) (k : T.central a) (w : T.Receipts B E) :
    0 ≤ T.patch B a+T.patch B b+T.patch B c := by
  have y := g.center_turn.mpr k
  have z := g.rotate.rotate.center_turn.mp k
  rcases g.hot_cases k w.rect with ⟨r,s,t⟩|⟨r,s,t⟩|⟨r,s,t⟩|⟨r,s,t⟩
  · obtain ⟨u,v,h⟩ := g.via_inner ⟨k,r⟩ w.entries
    obtain ⟨m,n,d⟩ := g.rotate.via_inner ⟨y,s⟩ w.entries
    obtain ⟨i,j,l⟩ := g.rotate.rotate.via_inner ⟨z,t⟩ w.entries
    have e := closed_bill w.rim u v i j m n
    omega
  · exact g.open_sum k w r s t
  · have h := g.rotate.open_sum y w s t r;omega
  · have h := g.rotate.rotate.open_sum z w t r s;omega
end


end Net
end Crown.Frame
