import Class12.Basic

/-!
Insert whole positive relators. Two words represent the same element
precisely when they admit a common expansion. The diamond property of
insertions proves transitivity of this relation.
-/
namespace Class12
open List

def Step (u v : List L) : Prop :=
  ∃ s t i, u = s ++ t ∧ v = s ++ rel i ++ t

inductive Exp (u : List L) : List L → Prop
  | refl : Exp u u
  | more {v w} : Exp u v → Step v w → Exp u w

theorem Step.diamond {u v w} (a : Step u v) (b : Step u w) :
    ∃ z, Step v z ∧ Step w z := by
  obtain ⟨s,t,i,rfl,rfl⟩ := a
  obtain ⟨r,f,j,e,rfl⟩ := b
  rcases append_eq_append_iff.mp e with ⟨k,rfl,rfl⟩ | ⟨k,rfl,rfl⟩
  · exact ⟨s ++ rel i ++ k ++ rel j ++ f,
      ⟨s ++ rel i ++ k,f,j,by simp,rfl⟩, ⟨s,k ++ rel j ++ f,i,by simp,by simp⟩⟩
  · exact ⟨r ++ rel j ++ k ++ rel i ++ t,
      ⟨r,k ++ rel i ++ t,j,by simp,by simp⟩, ⟨r ++ rel j ++ k,t,i,by simp,rfl⟩⟩

theorem Exp.trans {u v w} (a : Exp u v) (b : Exp v w) : Exp u w := by
  induction b with
  | refl => exact a
  | more _ h ih => exact ih.more h

theorem Exp.strip {u v w} (a : Exp u v) (b : Step u w) :
    ∃ z, Step v z ∧ Exp w z := by
  induction a with
  | refl => exact ⟨w,b,.refl⟩
  | more _ h ih =>
    obtain ⟨z,hz,f⟩ := ih
    obtain ⟨_,g,k⟩ := h.diamond hz
    exact ⟨_,g,f.more k⟩

theorem Exp.diamond {u v w} (a : Exp u v) (b : Exp u w) :
    ∃ z, Exp v z ∧ Exp w z := by
  induction a with
  | refl => exact ⟨w,b,.refl⟩
  | more _ h ih =>
    obtain ⟨z,hz,f⟩ := ih
    obtain ⟨_,g,k⟩ := hz.strip h
    exact ⟨_,k,f.more g⟩

theorem Exp.append {u v} (a : Exp u v) (l : List L) : Exp (u++l) (v++l) := by
  induction a with
  | refl => exact .refl
  | more _ h ih =>
    obtain ⟨s,t,i,rfl,rfl⟩ := h
    exact ih.more ⟨s,t++l,i,by simp,by simp⟩

def Join (u v : List L) := ∃ w, Exp u w ∧ Exp v w

theorem Join.trans {u v w} (a : Join u v) (b : Join v w) : Join u w := by
  obtain ⟨_,h,g⟩ := a
  obtain ⟨_,f,k⟩ := b
  obtain ⟨_,r,s⟩ := g.diamond f
  exact ⟨_,h.trans r,k.trans s⟩

theorem Join.append {u v} (a : Join u v) (l : List L) : Join (u++l) (v++l) := by
  obtain ⟨_,h,g⟩ := a
  exact ⟨_,h.append l,g.append l⟩

def words : Setoid (List L) where
  r := Join
  iseqv := ⟨fun u => ⟨u,.refl,.refl⟩,
    fun ⟨w,h,g⟩ => ⟨w,g,h⟩, Join.trans⟩

/- The positions of a common expansion are distinct labelled edges.
   On its linear ordering, V records prefix sums of X in Z/2. -/
def Line (X V : Paint) (s : Bool) (r : Row) (t : Bool) : Prop :=
  s :: r.map (fun e => V e ^^ X e) = r.map V ++ [t]

@[simp] theorem line_nil {X V s t} : Line X V s [] t ↔ s = t := by
  simp [Line]

theorem line_cons {X V s t e r} :
    Line X V s (e::r) t ↔ s = V e ∧ Line X V (V e ^^ X e) r t := by
  simp [Line]

theorem line_append {X V s t l r} :
    Line X V s (l++r) t ↔ ∃ b, Line X V s l b ∧ Line X V b r t := by
  induction l generalizing s with
  | nil => simp
  | cons e l ih => simp only [cons_append, line_cons, ih]; grind

theorem Line.finish {X V s t l} (h : Line X V s l t) :
    (s ^^ par X l) = t := by
  induction l generalizing s with
  | nil => simpa [par] using h
  | cons e l ih =>
    rw [line_cons] at h
    rw [h.1, par, ← Bool.xor_assoc]
    exact ih h.2

theorem Line.integral {X V s l} (h : Line X V s l s) : Integral X V l := by
  cases l with
  | nil => rfl
  | cons e l =>
    rw [line_cons] at h
    simp only [Integral, roll, map_append, map_cons, map_nil]
    exact (show (V e ^^ X e) :: l.map (fun d => V d ^^ X d) =
        l.map V ++ [V e] from h.1 ▸ h.2).symm

theorem prefix_paint (X : Paint) (s : Bool) {l : Row} (nd : l.Nodup) :
    ∃ V t, Line X V s l t := by
  induction l generalizing s with
  | nil => exact ⟨X,s,by simp⟩
  | cons e l ih =>
    rw [nodup_cons] at nd
    obtain ⟨V,t,h⟩ := ih (s ^^ X e) nd.2
    let U : Paint := fun d => if d=e then s else V d
    have he : U e = s := by simp [U]
    have eq : ∀ d ∈ l, U d = V d :=
      fun d hd => ite_eq_right (fun (g : d = e) => nd.1 (g ▸ hd))
    refine ⟨U,t,line_cons.mpr ⟨he.symm,?_⟩⟩
    unfold Line
    rw [he, map_inj_left.mpr eq, map_inj_left.mpr
      (show ∀ d ∈ l, (U d ^^ X d) = (V d ^^ X d) from fun d hd => by rw [eq d hd])]
    exact h


/-- Read an expansion backwards, keeping the original edge identities.
    A newly removed relator of parity zero leaves the prefix values of
    all surviving edges unchanged. -/
theorem extract {u v} (h : Exp u v) (A : Row) (hv : A.map Prod.fst = v) :
    ∃ B : Row, ∃ P : Rows, B.map Prod.fst = u ∧
      (∀ p ∈ P, Square p) ∧ A.Perm (B ++ P.flatten) ∧
      ∀ X V, (∀ p ∈ B::P, par X p = false) → (∃ t, Line X V false A t) →
        ∀ p ∈ B::P, Integral X V p := by
  induction h generalizing A with
  | refl =>
    refine ⟨A, [], hv, by simp, by simp, ?_⟩
    intro X V hp hl
    obtain ⟨t,ht⟩ := hl
    have e := ht.finish
    rw [hp A (by simp), Bool.false_xor] at e
    subst t
    simpa using ht.integral
  | more _ step ih =>
    obtain ⟨s,t,i,rfl,rfl⟩ := step
    obtain ⟨g,r,rfl,hg,hr⟩ := map_eq_append_iff.mp hv
    obtain ⟨l,p,rfl,hl,hp⟩ := map_eq_append_iff.mp hg
    obtain ⟨B,P,hB,sq,perm,integ⟩ := ih (l++r) (by simp [hl,hr])
    refine ⟨B,p::P,hB,forall_mem_cons.mpr ⟨⟨i,hp⟩,sq⟩,?_,?_⟩
    · rw [flatten_cons, append_assoc]
      exact (perm_append_comm_assoc l p r).trans
        ((perm.append_left p).trans (perm_append_comm_assoc p B _))
    · intro X V hz hline
      obtain ⟨d,hd⟩ := hline
      obtain ⟨c,hc,hd⟩ := line_append.mp hd
      obtain ⟨b,hb,hc⟩ := line_append.mp hc
      have e := hc.finish
      rw [hz p (by simp), Bool.xor_false] at e
      subst c
      have rest := integ X V (fun a ha => hz a (by simp at ha ⊢; exact ha.imp_right Or.inr))
        ⟨_,line_append.mpr ⟨_,hb,hd⟩⟩
      rw [forall_mem_cons] at rest
      exact forall_mem_cons.mpr ⟨rest.1,forall_mem_cons.mpr ⟨hc.integral,rest.2⟩⟩

def mark : List L → Row
  | [] => []
  | a::l => (a,l.length) :: mark l

theorem mark_good (l : List L) :
    (mark l).map Prod.fst = l ∧ (mark l).Nodup ∧ ∀ a ∈ mark l, a.2 < l.length := by
  induction l with
  | nil => simp [mark]
  | cons a l ih =>
    rw [mark, map_cons, ih.1, nodup_cons]
    exact ⟨rfl, ⟨fun h => Nat.lt_irrefl _ (ih.2.2 _ h),ih.2.1⟩,
      forall_mem_cons.mpr ⟨Nat.lt_succ_self _,fun e he => Nat.lt_succ_of_lt (ih.2.2 _ he)⟩⟩

theorem diagram_of_join {W : List L} (h : Join [] W) :
    ∃ P Q B, Diagram W P Q B := by
  obtain ⟨v,e,f⟩ := h
  obtain ⟨hv,nd,_⟩ := mark_good v
  obtain ⟨T,P,hT,pos,a,hp⟩ := extract e _ hv
  obtain ⟨B,Q,hB,neg,b,hq⟩ := extract f _ hv
  obtain rfl := map_eq_nil_iff.mp hT
  rw [nil_append] at a
  refine ⟨P,Q,B,pos,neg,hB,a.symm.trans b,a.nodup_iff.mp nd,?_⟩
  intro X xp xq
  obtain ⟨V,t,ht⟩ := prefix_paint X false nd
  refine ⟨V,?_,hq X V xq ⟨t,ht⟩⟩
  have h' := hp X V (forall_mem_cons.mpr ⟨rfl,xp⟩) ⟨t,ht⟩
  exact (forall_mem_cons.mp h').2

end Class12
