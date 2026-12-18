import Class12.Slots

/-!
Materialize the three legal square shapes and the exterior. An edge is
the first half of a double precisely when the vertex permutation fixes it.
-/
namespace Class12
open List

def tagList (v : Motion) : Row → List Tag
  | [a,b,_,_] => if v a = a then [12,7,8,9]
                 else if v b = b then [4,11,5,6]
                 else [0,1,2,3]
  | _ => []

def Fits (s v : Motion) (u : D → Slot) (t : D → Tag) (e : D) : Prop :=
  slot (t e) = u e ∧ t (s e) = nextTag (t e) ∧ (first (t e) ↔ v e = e)

theorem tag_assignment {P : Rows} (v : Motion) (nd : P.flatten.Nodup)
    (sq : ∀ z ∈ P, Square z) : ∃ t, ∀ z ∈ P, z.map t = tagList v z := by
  apply assign nd
  intro z hz
  obtain ⟨a,b,c,d,rfl,_⟩ := square_form (sq _ hz)
  simp only [tagList]
  split <;> try rfl
  split <;> rfl

theorem fit_square {s v : Motion} {u : D → Slot} {t : D → Tag} {z : Row}
    (sq : Square z) (rot : z.map s = roll z) (mk : z.map u = slotList)
    (tags : z.map t = tagList v z) (sh : ∀ e ∈ z, Short s v u e) :
    (∀ e ∈ z, Fits s v u t e) ∧ (z.map (budget ∘ t)).sum = 12 := by
  obtain ⟨a,b,c,d,rfl,_⟩ := square_form sq
  simp only [roll,cons_append,nil_append,slotList,map_cons,map_nil,cons.injEq,and_true] at rot mk
  obtain ⟨sa,sb,sc,sd⟩ := rot
  obtain ⟨ua,ub,uc,ud⟩ := mk
  have na := sh a (by simp)
  have nc : v c ≠ c := by
    intro h
    have hc := (sh c (by simp) h).1
    rw [uc] at hc
    exact (by decide : ¬((2 : Slot) = 0 ∨ (2 : Slot) = 1)) hc
  have nd : v d ≠ d := by
    intro h
    have hd := (sh d (by simp) h).1
    rw [ud] at hd
    exact (by decide : ¬((3 : Slot) = 0 ∨ (3 : Slot) = 1)) hd
  by_cases va : v a = a
  · have vb := (na va).2
    rw [sa] at vb
    simp only [tagList,ite_eq_left va,map_cons,map_nil,cons.injEq,and_true] at tags
    obtain ⟨ta,tb,tc,td⟩ := tags
    simp only [forall_mem_cons,not_mem_nil,false_implies,forall_const,and_true,Fits,sa,sb,sc,sd,ta,tb,tc,td,
      ua,ub,uc,ud,va,vb,nc,nd,Function.comp_def,map_cons,map_nil]
    decide
  by_cases vb : v b = b
  · simp only [tagList,ite_eq_right va,ite_eq_left vb,map_cons,map_nil,cons.injEq,and_true] at tags
    obtain ⟨ta,tb,tc,td⟩ := tags
    simp only [forall_mem_cons,not_mem_nil,false_implies,forall_const,and_true,Fits,sa,sb,sc,sd,ta,tb,tc,td,
      ua,ub,uc,ud,va,vb,nc,nd,Function.comp_def,map_cons,map_nil]
    decide
  · simp only [tagList,ite_eq_right va,ite_eq_right vb,map_cons,map_nil,cons.injEq,and_true] at tags
    obtain ⟨ta,tb,tc,td⟩ := tags
    simp only [forall_mem_cons,not_mem_nil,false_implies,forall_const,and_true,Fits,sa,sb,sc,sd,ta,tb,tc,td,
      ua,ub,uc,ud,va,vb,nc,nd,Function.comp_def,map_cons,map_nil]
    decide


theorem square_sum {P : Rows} {w : D → Nat} (h : ∀ z ∈ P, (z.map w).sum = 12) :
    (P.flatten.map w).sum = 12 * P.length := by
  induction P with
  | nil => simp
  | cons z P ih =>
    rw [forall_mem_cons] at h
    rw [flatten_cons,map_append,sum_append,h.1,ih h.2,length_cons]
    omega

theorem fit_regular {P : Rows} {s v : Motion} {u : D → Slot} {t : D → Tag}
    (sq : ∀ z ∈ P, Square z) (rot : Rotates s P) (mk : Slots P u)
    (tags : ∀ z ∈ P, z.map t = tagList v z) (sh : ∀ e ∈ P.flatten, Short s v u e) :
    (∀ e ∈ P.flatten, Fits s v u t e) ∧ (P.flatten.map (budget ∘ t)).sum = 12 * P.length := by
  have h (z) (hz : z ∈ P) := fit_square (sq z hz) (rot z hz) (mk z hz)
    (tags z hz) (fun e he => sh e (row_sub hz he))
  refine ⟨?_,square_sum (fun z hz => (h z hz).2)⟩
  intro e he
  obtain ⟨z,hz,he'⟩ := mem_flatten.mp he
  exact (h z hz).1 e he'

theorem fit_rim {B : Row} {s v : Motion} {u : D → Slot} {t : D → Tag}
    (rot : B.map s = roll B) (mk : ∀ e ∈ B, u e = 4)
    (tags : ∀ e ∈ B, t e = 10) (sh : ∀ e ∈ B, Short s v u e) :
    (∀ e ∈ B, Fits s v u t e) ∧ (B.map (budget ∘ t)).sum = 6 * B.length := by
  constructor
  · intro e he
    have g : s e ∈ B := (rot ▸ roll_perm B : (B.map s).Perm B).subset (mem_map_of_mem he)
    have h : v e ≠ e := by
      intro fixed
      have a := (sh _ he fixed).1
      rw [mk e he] at a
      exact (by decide : ¬((4 : Slot) = 0 ∨ (4 : Slot) = 1)) a
    rw [Fits,tags _ g,tags e he,mk e he]
    simp only [h]
    decide
  · have a : B.map (budget ∘ t) = B.map (fun _ => 6) := by
      apply map_inj_left.mpr
      intro e he
      rw [Function.comp_apply,tags _ he]
      rfl
    rw [a,map_const',sum_replicate_nat,Nat.mul_comm]

structure Marked {P Q : Rows} {B : Row} {m : Bool} {r : Rotations P (B::Q)}
    (f : Frame m r) where
  i : D → Tag
  j : D → Tag
  left : ∀ e ∈ P.flatten, Fits r.p r.v f.u i e
  right : ∀ e ∈ P.flatten, Fits r.q r.v f.w j e
  pos : (P.flatten.map (budget ∘ i)).sum = 12 * P.length
  neg : (P.flatten.map (budget ∘ j)).sum = 6 * B.length + 12 * Q.length

theorem marking {P Q : Rows} {B : Row} {m : Bool} {r : Rotations P (B::Q)}
    (f : Frame m r) (sp : ∀ z ∈ P, Square z) (sq : ∀ z ∈ Q, Square z) :
    Nonempty (Marked f) := by
  obtain ⟨i,hi⟩ := tag_assignment r.v r.distinct sp
  have nd := r.pair.nodup_iff.mp r.distinct
  obtain ⟨k,hk⟩ := tag_assignment r.v (nodup_cons_parts nd).2.1 sq
  obtain ⟨j,hb,hj⟩ := patch nd (fun _ => (10 : Tag)) k
  have sh (e) (he : e ∈ B ++ Q.flatten) := (f.short (r.pair.symm.subset he)).2
  have rot := forall_mem_cons.mp r.neg
  obtain ⟨left,pos⟩ := fit_regular sp r.pos f.pos hi (fun _ h => (f.short h).1)
  obtain ⟨neg,g⟩ := fit_regular sq rot.2 f.neg (fun z hz => (hj z hz).trans (hk z hz))
    (fun _ h => sh _ (mem_append_right _ h))
  obtain ⟨rim,k'⟩ := fit_rim rot.1 f.rim (map_inj_left.mp hb)
    (fun _ h => sh _ (mem_append_left _ h))
  refine ⟨i,j,left,?_,pos,?_⟩
  · intro e he
    exact (mem_append.mp (r.pair.subset he : e ∈ B ++ Q.flatten)).elim (rim e) (neg e)
  · rw [permNat r.pair,flatten_cons,map_append,sum_append,g,k']

namespace Marked
variable {P Q : Rows} {B : Row} {m : Bool} {r : Rotations P (B::Q)} {f : Frame m r}
    (t : Marked f)

/-- The second halves on opposite sides really do have a common
    first half. Surjectivity of each face rotation provides it. -/
theorem paired_half {e} (he : e ∈ P.flatten) : second (t.i e) ↔ second (t.j e) := by
  constructor
  · intro h
    obtain ⟨a,ha,rfl⟩ := mem_map.mp (r.pp.symm.subset he)
    rw [(t.left a ha).2.1,second_next] at h
    have same := (t.left a ha).2.2.mp h
    have link := r.link a ha
    rw [same] at link
    rw [link,(t.right a ha).2.1,second_next,(t.right a ha).2.2]
    exact same
  · intro h
    obtain ⟨a,ha,rfl⟩ := mem_map.mp (r.pq.symm.subset he)
    rw [(t.right a ha).2.1,second_next] at h
    have same := (t.right a ha).2.2.mp h
    have link := r.link a ha
    rw [same] at link
    rw [← link,(t.left a ha).2.1,second_next,(t.left a ha).2.2]
    exact same

theorem allowed {e} (he : e ∈ P.flatten) : Allowed (t.i e) (t.j e) := by
  refine ⟨?_,(t.left e he).2.2.trans (t.right e he).2.2.symm,t.paired_half he⟩
  rw [(t.left e he).1,(t.right e he).1]
  exact f.different e he

end Marked

end Class12
