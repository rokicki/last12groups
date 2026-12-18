import Class12.Fold

/-!
Store every permutation of the finite edge set as a total function on D.
For positive and negative face rotations p, q the vertex rotation v
is characterized on this set by p (v e) = q e.
-/
namespace Class12
open List

abbrev Motion := D → D
def Rotates (p : Motion) (P : Rows) := ∀ r ∈ P, r.map p = roll r

theorem on_set {A : Row} {p : Motion} (pm : (A.map p).Perm A)
    {e} (he : e ∈ A) : p e ∈ A :=
  pm.subset (mem_map_of_mem he)

theorem split_perm {r A : Row} (nd : r.Nodup) (sub : r ⊆ A) :
    ∃ s, A.Perm (r ++ s) := by
  induction r generalizing A with
  | nil => exact ⟨A,.refl _⟩
  | cons e r ih =>
    rw [nodup_cons] at nd
    obtain ⟨l,t,rfl⟩ := mem_iff_append.mp (sub (by simp : e ∈ e::r))
    have sub' : r ⊆ l ++ t := by
      intro x h
      have hx : x ∈ e :: (l++t) := perm_middle.subset (sub (mem_cons_of_mem _ h))
      exact (mem_cons.mp hx).resolve_left (fun eq => nd.1 (eq ▸ h))
    obtain ⟨s,hs⟩ := ih nd.2 sub'
    exact ⟨s,perm_middle.trans (hs.cons e)⟩

theorem cycle_extend {v : Motion} {A : Row} (nd : A.Nodup) (pm : (A.map v).Perm A)
    (a : D) (r : Row) (b : D) (h : (a::r).map v = r ++ [b])
    (d : (a::r).Nodup) (sub : (a::r) ⊆ A) :
    ∃ z : Row, z ≠ [] ∧ z.Nodup ∧ z ⊆ A ∧ z.map v = roll z := by
  by_cases close : b=a
  · subst b
    exact ⟨a::r,by simp,d,sub,h⟩
  obtain ⟨t,ht⟩ := split_perm d sub
  have mapped := (ht.map v).nodup_iff.mp (pm.nodup_iff.mpr nd)
  rw [map_append,h,nodup_append,nodup_append] at mapped
  have fresh : b ∉ a::r := fun hb =>
    (mem_cons.mp hb).elim close (fun h' => mapped.1.2.2 b h' b (by simp) rfl)
  have mem : b ∈ A := pm.subset ((ht.map v).symm.subset (by rw [map_append,h]; simp))
  have d' : ((a::r) ++ [b]).Nodup := nodup_append.mpr
    ⟨d,by simp, fun i hi j hj eq => by
      obtain rfl := mem_singleton.mp hj
      exact fresh (eq ▸ hi)⟩
  have sub' : ((a::r) ++ [b]) ⊆ A := by
    intro i hi
    rcases mem_append.mp hi with e|e
    · exact sub e
    · exact (mem_singleton.mp e).symm ▸ mem
  have step : ((a::r) ++ [b]).map v = r ++ [b] ++ [v b] := by rw [map_append,h]; rfl
  exact cycle_extend nd pm a (r++[b]) (v b) step d' sub'
termination_by A.length - r.length
decreasing_by
  have lim := d.length_le_of_subset sub
  simp at lim ⊢
  omega

theorem cycles {v : Motion} {A : Row} (nd : A.Nodup) (pm : (A.map v).Perm A) :
    ∃ Z : Rows, Z.flatten.Perm A ∧ (∀ z ∈ Z, z ≠ []) ∧ Rotates v Z := by
  cases A with
  | nil => exact ⟨[],.nil,by simp,by simp [Rotates]⟩
  | cons a A =>
    obtain ⟨z,hz,d,sub,step⟩ := cycle_extend nd pm a [] (v a) rfl (by simp) (by simp)
    obtain ⟨t,ht⟩ := split_perm d sub
    have nt := (nodup_append.mp (ht.nodup_iff.mp nd)).2.1
    have pr := (ht.map v).symm.trans (pm.trans ht)
    rw [map_append,step] at pr
    have pt := (perm_append_left_iff z).mp
      (((roll_perm z).symm.append_right _).trans pr)
    obtain ⟨Z,ps,ne,rs⟩ := cycles nt pt
    exact ⟨z::Z,(ps.append_left z).trans ht.symm,forall_mem_cons.mpr ⟨hz,ne⟩,
      forall_mem_cons.mpr ⟨step,rs⟩⟩
termination_by A.length
decreasing_by
  subst_vars
  have len := ht.length_eq
  have pos := length_pos_iff.mpr hz
  rw [len,length_append]
  omega

theorem perm_roll (P : Rows) : (P.map roll).flatten.Perm P.flatten := by
  induction P with
  | nil => exact .nil
  | cons x P ih => exact (roll_perm x).append ih

theorem rotates_of_map {P : Rows} {p : Motion}
    (h : P.flatten.map p = (P.map roll).flatten) : Rotates p P := by
  induction P with
  | nil => simp [Rotates]
  | cons r P ih =>
    rw [flatten_cons,map_append,map_cons,flatten_cons] at h
    obtain ⟨f,g⟩ := append_inj h (by rw [length_map,(roll_perm r).length_eq])
    exact forall_mem_cons.mpr ⟨f,ih g⟩

theorem face_rotation {P : Rows} (nd : P.flatten.Nodup) :
    ∃ p, Rotates p P ∧ (P.flatten.map p).Perm P.flatten := by
  obtain ⟨p,h⟩ := map_extends _ _ nd (perm_roll P).length_eq.symm
  exact ⟨p,rotates_of_map h,h.symm ▸ perm_roll P⟩

theorem vertex_rotation {p q : Motion} {A : Row}
    (nd : A.Nodup) (pp : (A.map p).Perm A) (pq : (A.map q).Perm A) :
    ∃ v : Motion, (A.map v).Perm A ∧ ∀ e ∈ A, p (v e) = q e := by
  obtain ⟨i,hi⟩ := map_extends (A.map p) A (pp.nodup_iff.mpr nd) pp.length_eq
  have pi : ∀ x ∈ A, p (i x) = x := by
    have m : (A.map p).map (p ∘ i) = (A.map p).map id := by rw [← map_map, hi,map_id]
    exact fun x hx => map_inj_left.mp m x (pp.symm.subset hx)
  refine ⟨i ∘ q,?_,fun e h => pi _ (on_set pq h)⟩
  rw [← map_map]
  have g := (pq.trans pp.symm).map i
  rwa [hi] at g


structure Rotations (P R : Rows) where
  p : Motion
  q : Motion
  v : Motion
  Z : Rows
  pos : Rotates p P
  neg : Rotates q R
  vert : Rotates v Z
  full : ∀ z ∈ Z, z ≠ []
  pair : P.flatten.Perm R.flatten
  distinct : P.flatten.Nodup
  vertices : Z.flatten.Perm P.flatten
  pp : (P.flatten.map p).Perm P.flatten
  pq : (P.flatten.map q).Perm P.flatten
  pv : (P.flatten.map v).Perm P.flatten
  link : ∀ e ∈ P.flatten, p (v e) = q e

theorem rotations {P R : Rows} (pair : P.flatten.Perm R.flatten) (nd : P.flatten.Nodup) :
    Nonempty (Rotations P R) := by
  obtain ⟨p,pos,pp⟩ := face_rotation nd
  obtain ⟨q,neg,pq⟩ := face_rotation (pair.nodup_iff.mp nd)
  have pm := (pair.map q).trans (pq.trans pair.symm)
  obtain ⟨v,pv,link⟩ := vertex_rotation nd pp pm
  obtain ⟨Z,vertices,full,vert⟩ := cycles nd pv
  exact ⟨p,q,v,Z,pos,neg,vert,full,pair,nd,vertices,pp,pm,pv,link⟩

end Class12
