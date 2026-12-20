import Crown.Order

/-! A closed list of triangle rows is the same as an edge pairing. -/
namespace Crown.Frame
open List Col
open Class12 (D Row Rows Paint par par_perm Integral Exact roll roll_perm
  Motion Rotates Rotations on_set injective_on map_extends nodup_cons_parts
  row_sub allperm par_point par_map par_xor par_agree)
variable {d : Job} {F : Frame d} {u : F.Names} {P Q : Rows} {r s : Row} {n : Int}

namespace Loop
variable {α : Type} {a b c : Ray} {L M N : Loop} {K J : Loops}
variable {X V : Paint} {f : Ray -> α} {v w : α}

open Net

theorem unroll (P : Rows) (b : Bool) :
    (P.map (order b)).flatten.Perm (P.flatten.map (fun i => (i,b))) := by
  induction P with
  | nil => exact .nil
  | cons r P ih =>
    rw [map_cons,flatten_cons,flatten_cons,map_append]
    exact (order_perm _ _).append ih

theorem faces_perm (P Q : Rows) :
    (faces P Q).flatten.Perm (P.flatten.map outs ++ Q.flatten.map ins) := by
  rw [faces,flatten_append]
  exact (unroll P true).append (unroll Q false)

theorem faces_net (T : Net F) : (faces T.P T.Q).flatten.Perm T.rays :=
  (faces_perm _ _).trans (perm_append_comm.trans
    ((T.m.pair.symm.map ins).append (Perm.refl _)))

theorem complete_net (T : Net F) : Complete (faces T.P T.Q) := by
  refine ⟨Solid.reorder (L:=T.rays) ⟨T.rays_nd,fun _ h =>
    in_rays.mpr (in_rays.mp h).rev⟩ (faces_net T).symm,?_⟩
  exact (ordered_plan (fun r m => (T.m.pos r m).len)
    (fun r m => (T.m.neg r m).len)).mpr T.m.plan

theorem pair_order (h : Solid (faces P Q).flatten) :
    P.flatten.Perm Q.flatten ∧ P.flatten.Nodup := by
  have k := h.reorder (faces_perm P Q)
  have x := nodup_append.mp k.nd
  have e : P.flatten.Nodup := by
    have g := x.1
    rw [Nodup,pairwise_map] at g
    exact Pairwise.imp (fun p eq => p (congrArg outs eq)) g
  have f : Q.flatten.Nodup := by
    have g := x.2.1
    rw [Nodup,pairwise_map] at g
    exact Pairwise.imp (fun p eq => p (congrArg ins eq)) g
  refine ⟨(perm_ext_iff_of_nodup e f).mpr (fun i => ?_),e⟩
  have a : outs i ∈ P.flatten.map outs ++ Q.flatten.map ins ↔ i ∈ P.flatten := by
    generalize P.flatten = A
    generalize Q.flatten = B
    simp [outs,ins]
  have b : ins i ∈ P.flatten.map outs ++ Q.flatten.map ins ↔ i ∈ Q.flatten := by
    generalize P.flatten = A
    generalize Q.flatten = B
    simp [outs,ins]
  exact ⟨fun r => b.mp (k.rev _ (a.mpr r)),fun r => a.mp (k.rev _ (b.mpr r))⟩

theorem tag_perm (S : Site F) (h : Complete (faces P Q))
    (p : ∀ r ∈ P, r.length = 3) (q : ∀ r ∈ Q, r.length = 3)
    (g : ∀ l ∈ faces P Q, Closed S.tag l) :
    let tag := fun i => S.tag (ins i)
    ((faces P Q).flatten.map S.tag).Perm (P.flatten.map tag ++ P.flatten.map tag) := by
  let tag := fun i => S.tag (ins i)
  let start := fun i => S.tag (outs i)
  have c := ordered_tags S p q g
  have t (L : Rows) (s : L ⊆ P) : (L.flatten.map tag).Perm (L.flatten.map start) := by
    induction L with
    | nil => exact .nil
    | cons r L ih =>
      have m := cons_subset.mp s
      rw [flatten_cons,map_append,map_append]
      have b : r.map tag = roll (r.map start) := c r (mem_append_left _ m.1)
      rw [b]
      exact (roll_perm _).append (ih m.2)
  refine ((faces_perm P Q).map S.tag).trans ?_
  rw [map_append,map_map,map_map]
  exact (t P (fun _ z => z)).symm.append ((pair_order h.solid).1.symm.map tag)

end Loop
end Crown.Frame
