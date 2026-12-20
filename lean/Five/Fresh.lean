import Five.Graft

/-! Set aside fresh edge numbers for a second sphere. -/
namespace Crown.Frame
open List Col
open Class12 (D Row Rows Paint par par_perm Integral Exact roll roll_perm
  Motion Rotates Rotations on_set injective_on map_extends nodup_cons_parts
  row_sub allperm par_point par_map par_xor par_agree)
variable {d : Job} {F : Frame d} {u : F.Names} {P Q : Rows} {r s : Row} {n : Int}

variable {A B : Rows} {x y : Row} {f : D → D}

variable {v : F.Names}

theorem distinct_names (u v : F.Names) (P : Rows) :
    ∃ (w : F.Names) (f g : D → D),
      (∀ i ∈ P.flatten, w i = u i) ∧
      (∀ i, w (f i) = v i) ∧ (∀ i, g (f i) = i) ∧
      (∀ i, f i ∉ P.flatten) := by
  obtain ⟨n,h⟩ : ∃ n : Nat, ∀ i ∈ P.flatten, i.2 < n := by
    generalize P.flatten = L
    induction L with
    | nil => exact ⟨0,by simp⟩
    | cons i L ih =>
      obtain ⟨m,k⟩ := ih
      exact ⟨i.2 + m + 1,by rw [forall_mem_cons];exact ⟨by omega,fun j hj => by
        have := k j hj
        omega⟩⟩
  let f := fun i : D => (i.1,n+i.2)
  let g := fun i : D => (i.1,i.2-n)
  have gf (i) : g (f i) = i := by simp [g,f]
  refine ⟨fun i => if i.2 < n then u i else v (g i),f,g,
    fun i hi => ite_eq_left (h _ hi),?_,gf,?_⟩
  · intro i
    simp only [gf,ite_eq_right (show ¬ (f i).2 < n by dsimp [f];omega)]
  · intro i hi
    exact (Nat.not_lt.mpr (Nat.le_add_right _ _)) (h _ hi)

theorem Minimal.extend (m : Minimal u P Q n) (lab : ∀ i ∈ P.flatten, v i = u i) :
    Minimal v P Q n ∧ price v P Q = price u P Q := by
  have ep : P.map (map v) = P.map (map u) :=
    map_inj_left.mpr fun _ h => map_inj_left.mpr fun _ k => lab _ (row_sub h k)
  have eq : Q.map (map v) = Q.map (map u) :=
    map_inj_left.mpr fun _ h => map_inj_left.mpr fun _ k => lab _ (m.pair.symm.subset (row_sub h k))
  have prop {α : Type} (R : Rows) (e : R.map (map v) = R.map (map u)) (c : List F.Edge → α) :
      R.map (fun r => c (r.map v)) = R.map (fun r => c (r.map u)) := by
    simpa only [map_map,Function.comp_def] using congrArg (map c) e
  have p : price v P Q = price u P Q := by
    unfold price weight2 weight
    rw [prop P ep (fun z => (cost d (F.label z)).1),
      prop Q eq (fun z => (cost d (F.label z)).1),
      prop P ep (fun z => (cost d (F.label z)).2),
      prop Q eq (fun z => (cost d (F.label z)).2)]
  refine ⟨⟨⟨?_,?_,m.pair,m.distinct,m.plan,?_⟩,m.nonzero,?_⟩,p⟩
  · intro r h
    unfold Face
    rw [map_inj_left.mp ep r h];exact m.pos r h
  · intro r h
    unfold Face
    rw [map_inj_left.mp eq r h];exact m.neg r h
  · unfold bill
    rw [prop P ep (fun z => entry d (F.label z) Col.x),
      prop Q eq (fun z => entry d (F.label z) Col.x)]
    exact m.value
  · rw [p];exact m.small

theorem MapPair.retag (m : F.MapPair u P Q n) {g : D → D}
    (lab : ∀ i, v (f i) = u i) (gf : ∀ i, g (f i) = i) :
    F.MapPair v (P.map (map f)) (Q.map (map f)) n ∧
    price v (P.map (map f)) (Q.map (map f)) = price u P Q := by
  have l (r : Row) : (r.map f).map v = r.map u := by rw [map_map];exact map_inj_left.mpr fun _ _ => lab _
  have tr (R : Rows) (h : ∀ r ∈ R, F.Face u r) : ∀ s ∈ R.map (map f), F.Face v s := by
    intro s hs
    obtain ⟨r,hr,rfl⟩ := mem_map.mp hs
    unfold Face
    rw [l];exact h r hr
  refine ⟨⟨tr _ m.pos,tr _ m.neg,?_,?_,?_,?_⟩,?_⟩
  · rw [← map_flatten,← map_flatten]
    exact m.pair.map f
  · rw [← map_flatten]
    exact Pairwise.map f (fun i j ne e => ne (by rw [← gf i,e,gf])) m.distinct
  · intro X xp xq
    obtain ⟨V,h,k⟩ := m.plan (X ∘ f)
      (fun r hr => by rw [← par_map];exact xp _ (mem_map_of_mem hr))
      (fun r hr => by rw [← par_map];exact xq _ (mem_map_of_mem hr))
    have r (R : Rows) (ip : ∀ r ∈ R, Integral (X ∘ f) V r) :
        ∀ r ∈ R.map (map f), Integral X (V ∘ g) r := by
      intro s hs
      obtain ⟨t,ht,rfl⟩ := mem_map.mp hs
      simpa only [Integral,Class12.roll_map,map_map,Function.comp_def,gf] using ip _ ht
    exact ⟨_,r _ h,r _ k⟩
  · simpa only [bill,map_map,Function.comp_def,l] using m.value
  · simp only [price,weight2,weight,map_map,Function.comp_def,l]

end Crown.Frame
