import Crown.Boundary

/-! Close one side of a two-edge cut by relabeling an edge.
Extend a coloring through the other side by a coloring of the
three edge colors. -/
namespace Crown.Frame
open List Col
open Class12 (D Row Rows Paint par par_perm Integral Exact roll roll_perm
  Motion Rotates Rotations on_set injective_on map_extends nodup_cons_parts
  row_sub allperm par_point par_map par_xor par_agree)
variable {d : Job} {F : Frame d} {u : F.Names} {P Q : Rows} {r s : Row} {n : Int}


variable {A B C E : Rows} {a b : D}

def joinSide (a b i : D) := if i=b then a else i

theorem joinName (e : u a = u b) (i) : u (joinSide a b i) = u i := by
  unfold joinSide; split
  · subst i; exact e
  · rfl

theorem joinLabels (e : u a = u b) (r : Row) :
    (r.map (joinSide a b)).map u = r.map u := by
  rw [map_map]
  exact map_inj_left.mpr fun i _ => joinName e i

theorem Side.matched (h : Side A C a b) (p : A.flatten.Nodup) (q : C.flatten.Nodup) :
    A.flatten.Perm (C.map (map (joinSide a b))).flatten := by
  rw [<-map_flatten]
  have nd : (C.flatten.map (joinSide a b)).Nodup := by
    apply pairwise_map.mpr
    refine Pairwise.imp_of_mem ?_ q
    intro i j hi hj ne e
    have fi : i ≠ a := fun z => h.noL (z ▸ hi)
    have fj : j ≠ a := fun z => h.noL (z ▸ hj)
    unfold joinSide at e
    split at e <;> split at e <;> solve | contradiction | exact ne (by subst_vars; rfl) | exact fj e.symm | exact fi e
  apply (perm_ext_iff_of_nodup p nd).mpr
  intro i
  rw [mem_map]
  constructor
  · intro hi
    by_cases f : i=a
    · exact ⟨b,h.neg,by simp [joinSide,f]⟩
    have g : i ≠ b := fun eq => h.noR (eq ▸ hi)
    exact ⟨i,(h.other i f g).mp hi,by simp [joinSide,g]⟩
  · rintro ⟨j,hj,rfl⟩
    by_cases f : j=b
    · simpa only [joinSide,f,ite_true] using h.pos
    have g : j ≠ a := fun eq => h.noL (eq ▸ hj)
    simpa only [joinSide,f,ite_false] using (h.other j g f).mpr hj

def twoColors (u : F.Names) (i : Col) (x : Bool) : Paint :=
  fun e => if (u e).1 = pred i then false else x

theorem two_flat (t : F.Face u r) (i : Col) (v : Bool) :
    par (twoColors u i v) r = false := by
  obtain ⟨a,b,c,_,_,rfl,l,m,n,_⟩ := t.raw
  cases i <;> cases v <;> simp [twoColors,pred,l,m,n,par]

def Locked (P Q : Rows) (a b : D) :=
  ∀ X V, (∀ r ∈ P, Integral X V r) -> (∀ r ∈ Q, Integral X V r) -> V a = V b

theorem Side.plan (h : Side A C a b) (eq : u a = u b)
    (M : F.MapPair u (A++B) (C++E) n) (v : Locked (A++B) (C++E) a b) :
    Exact A (C.map (map (joinSide a b))) := by
  have hP := M.distinct
  have hQ := M.pair.nodup_iff.mp M.distinct
  rw [flatten_append,nodup_append] at hP hQ
  intro X l m
  let Z := twoColors u (u a).1 (X a)
  have za : Z a = X a := by
    have e : (u a).1 ≠ pred (u a).1 := by cases (u a).1 <;> decide
    exact ite_eq_right e
  have zb : Z b = X a := by
    unfold Z twoColors
    rw [<-eq];exact za
  let Y := fun i => if i ∈ A.flatten then X i else Z i
  have left (i) (e : i ∈ A.flatten) : Y i = X i := ite_eq_left e
  have right (i) (e : i ∈ C.flatten) : Y i = X (joinSide a b i) := by
    by_cases k : i=b
    · subst i
      simp only [Y,joinSide,h.noR,ite_false,ite_true,zb]
    have t : i ≠ a := fun f => h.noL (f ▸ e)
    rw [left i ((h.other _ t k).mpr e),joinSide,ite_eq_right k]
  have bl (i) (e : i ∈ B.flatten) : Y i = Z i :=
    ite_eq_right (fun f => hP.2.2 i f i e rfl)
  have er (i) (e : i ∈ E.flatten) : Y i = Z i := by
    by_cases k : i=a
    · subst i;rw [left a h.pos,za]
    have t : i ∉ C.flatten := fun f => hQ.2.2 i f i e rfl
    have g : i ≠ b := fun z => t (z.symm ▸ h.neg)
    exact ite_eq_right (fun f => t ((h.other i k g).mp f))
  have p : Flat (A++B) Y := by
    intro r hr
    rcases mem_append.mp hr with r0|r0
    · exact (par_agree (fun e he => left e (row_sub r0 he))).trans (l r r0)
    · rw [par_agree (fun e he => bl e (row_sub r0 he))]
      exact two_flat (M.pos r hr) _ _
  have q : Flat (C++E) Y := by
    intro r hr
    rcases mem_append.mp hr with r0|r0
    · rw [par_agree (Y:=X ∘ joinSide a b) (fun e he => right e (row_sub r0 he)),<-par_map]
      exact m _ (mem_map_of_mem r0)
    · rw [par_agree (fun e he => er e (row_sub r0 he))]
      exact two_flat (M.neg r hr) _ _
  obtain ⟨V,s,t⟩ := M.plan Y p q
  have vf (i) : V (joinSide a b i) = V i := by
    unfold joinSide
    split
    · subst i;exact v Y V s t
    · rfl
  refine ⟨V,?_,?_⟩
  · intro r hr
    exact (s r (mem_append_left _ hr)).agree fun i e => left i (row_sub hr e)
  · intro r hr
    obtain ⟨r,hc,rfl⟩ := mem_map.mp hr
    exact (t r (mem_append_left _ hc)).push (fun i e => right i (row_sub hc e)) vf

end Crown.Frame
