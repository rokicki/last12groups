import Crown.Bills
/-! Reconstructing the map after changing the midpoint data. -/
namespace Crown.Frame
open List Col
open Class12 (D Row Rows Paint par par_perm Integral Exact roll roll_perm
  Motion Rotates Rotations on_set injective_on map_extends nodup_cons_parts
  row_sub allperm par_point par_map par_xor par_agree)
variable {d : Job} {F : Frame d} {u : F.Names} {P Q : Rows} {r s : Row} {n : Int}

theorem updated {v : F.Names} {a : D -> Ink} {k : Motion}
    (hf : F.Separated) (o : ∀ r ∈ P, F.Face u r) (h : Rotates k P)
    (c : ∀ i, (v i).1 = (u i).1)
    (w : ∀ i ∈ P.flatten, a (k i) = a i ∧
      (v (k i)).2 = F.go (v i).2 (v (k i)).1 (entry d (a i) (v (k i)).1)) :
    (∀ r ∈ P, F.Face v r) ∧ Colored v P a := by
  have aux (r : Row) (m : r ∈ P) :
      F.Face v r ∧ ∀ i ∈ r, a i = F.label (r.map v) := by
    obtain ⟨i,j,l,g,s,rfl,e,f,b,_⟩ := (o r m).raw
    have p := h _ m
    simp only [roll,map_cons,map_nil,cons_append,nil_append,cons.injEq,and_true] at p
    have c1 := c i
    have c2 := c j
    have c3 := c l
    rw [e] at c1
    rw [f] at c2
    rw [b] at c3
    have t := w i (row_sub m (by simp))
    have u := w j (row_sub m (by simp))
    rw [p.1,c2] at t
    rw [p.2.1,t.1,c3] at u
    have eq : [i,j,l].map v = F.face (v i).2 (a i) := by
      simp only [map_cons,map_nil,face,cons.injEq,and_true]
      exact ⟨Prod.ext c1 rfl,Prod.ext c2 t.2,Prod.ext c3 (by rw [u.2,t.2])⟩
    refine ⟨⟨_,_,eq⟩,?_⟩
    rw [eq,label_face hf]
    simp [t.1,u.1]
  exact ⟨fun r m => (aux r m).1,fun r m => (aux r m).2⟩

namespace Net
variable {T : Net F} {i j : D}
noncomputable section
namespace Pick
variable (S : Pick T)

def names (i : D) : F.Edge := (T.start i,S.value (ins i))

theorem positive : (∀ r ∈ T.P, F.Face S.names r) ∧
    Colored S.names T.P (fun i => S.label (outs i)) := by
  refine updated T.hf T.m.pos T.rot.pos (fun _ => rfl) ?_
  intro i e
  have h : T.ok (outs (T.p i)) := pe e
  have l : T.side (outs (T.p i)) = outs i := congrArg outs (basic e).1
  have a := S.label_side h
  have b := S.after h
  rw [l] at a
  unfold Aligned at b
  rw [l,<-a] at b
  have eq : ∀ i ∈ T.E, S.value (ins i) = S.value (outs i) :=
    fun i m => S.value_rev (a:=outs i) m
  refine ⟨a.symm,?_⟩
  change S.value (ins (T.p i)) =
    F.go (S.value (ins i)) (T.start (T.p i)) (entry d (S.label (outs i)) (T.start (T.p i)))
  rw [eq _ (pe e),eq _ e]
  have z := go_inv b
  change F.go (S.value (outs i)) (T.start (T.p i))
    (- -entry d (S.label (outs i)) (T.start (T.p i))) = _ at z
  rw [Int.neg_neg] at z
  exact z.symm

theorem negative : (∀ r ∈ T.Q, F.Face S.names r) ∧
    Colored S.names T.Q (fun i => S.label (ins i)) := by
  refine updated T.hf T.m.neg T.rot.neg (fun _ => rfl) ?_
  intro i m
  have e := T.m.pair.symm.subset m
  have h : T.ok (ins i) := e
  refine ⟨S.label_side h,?_⟩
  change S.value (ins (T.q i)) =
    F.go (S.value (ins i)) (T.start (T.q i)) (entry d (S.label (ins i)) (T.start (T.q i)))
  rw [(other e).2.2.1]
  exact (S.after h).symm

theorem same :
    F.bill S.names T.P - F.bill S.names T.Q = T.n ∧
    price S.names T.P T.Q = price T.u T.P T.Q := by
  rw [<-T.m.value]
  apply account_eq
  intro f
  have e := S.unchanged_cost f
  rw [ray_account T S.positive.1 S.negative.1 S.positive.2 S.negative.2,ray_total] at e
  omega

def recolor : Net F where
  u := S.names
  P := T.P
  Q := T.Q
  n := T.n
  m := {
    pos := S.positive.1
    neg := S.negative.1
    pair := T.m.pair
    distinct := T.m.distinct
    plan := T.m.plan
    value := S.same.1
    nonzero := T.m.nonzero
    small := by rw [S.same.2];exact T.m.small
  }
  hf := T.hf
  rot := T.rot
  a i := S.label (outs i)
  b i := S.label (ins i)
  ca := S.positive.2
  cb := S.negative.2

theorem new_ink (a : Ray) : S.recolor.ink a = S.label a := by
  obtain ⟨i,_|_⟩ := a <;> rfl

theorem new_home (a : Ray) : S.recolor.home a = T.home a := rfl
theorem new_val (a : Ray) : S.recolor.val a = T.val a := rfl

end Pick
end

end Net
end Crown.Frame
