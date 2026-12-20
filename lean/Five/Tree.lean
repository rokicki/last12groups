import Five.Correspond
/-! The matching-tree obstruction in terms of the two original spheres. -/
namespace Crown.Frame
open List Col
open Class12 (D Row Rows Paint par par_perm Integral Exact roll roll_perm
  Motion Rotates Rotations on_set injective_on map_extends nodup_cons_parts
  row_sub allperm par_point par_map par_xor par_agree)
variable {F : Frame .C5} {u : F.Names} {P Q : Rows} {r s : Row} {n : Int}

namespace Branch
variable {v : F.Names} {p : Branch} {L : List Branch} {A B : Rows}

theorem bound (M : Minimal u P Q n) (N : F.MapPair v A B 0)
    (hf : F.Separated) (score : price v A B = (44,30))
    (valid : ∀ t ∈ p::L, lawful u v P Q A B t)
    (root : agree u v p) (tree : span u v (fun q => follows u v q p) L)
    (nd : ((p::L).map (fun q => q.copy.line.map v)).Nodup) :
    ¬ Duo.big ((p::L).map (fun q => q.copy.ink)) := by
  obtain ⟨w,f,g,hu,hv,gf,fresh⟩ := distinct_names u v P
  have h : Place u v w P Q A B f p L :=
    ⟨valid,extend hf M.toMapPair N valid root tree,hu,hv,M.pos,M.neg,M.pair⟩
  obtain ⟨z,m⟩ := (M.extend hu).1.orient p.real.pos
  obtain ⟨k,s⟩ := (N.orient (!p.copy.pos)).retag hv gf
  rw [price_orient,score] at s
  rw [Bool.not_not] at k s
  have disj : ((signedRows P Q p.real.pos).flatten ++
      ((signedRows A B (!p.copy.pos)).map (map f)).flatten).Nodup := by
    refine nodup_append.mpr ⟨m.distinct,k.distinct,?_⟩
    intro i hi j hj eq
    rw [← map_flatten] at hj
    obtain ⟨e,_,rfl⟩ := mem_map.mp hj
    apply fresh e
    rw [← eq]
    unfold signedRows at hi
    split at hi
    · exact hi
    · exact M.pair.symm.subset hi
  have a : ((p::L).map (duo p f)).map (Duo.sig w) =
      (p::L).map (fun q => q.copy.line.map v) := by
    rw [map_map];exact map_inj_left.mpr fun q hq => h.sig hq
  have b : ((p::L).map (fun q => q.copy.line.map v)).map F.label =
      (p::L).map (fun q => q.copy.ink) := by
    rw [map_map];exact map_inj_left.mpr fun q hq => (valid _ hq).2.1.2
  rw [← b,← a,map_cons]
  refine Duo.limit m k disj s ?_ ?_ ⟨?_,a.symm ▸ nd⟩ ?_
  · rw [duo,ite_eq_left rfl];exact (valid _ mem_cons_self).1.1
  · rw [duo,ite_eq_left rfl];exact mem_map_of_mem (valid _ mem_cons_self).2.1.1
  · intro q hq
    rw [← map_cons] at hq
    obtain ⟨t,ht,rfl⟩ := mem_map.mp hq
    exact h.fits ht
  · exact tree.duos (fun _ e => h.links (mem_cons_of_mem _ e) mem_cons_self)
      (fun _ e _ r => h.links (mem_cons_of_mem _ e) (mem_cons_of_mem _ r))

end Branch
end Crown.Frame
