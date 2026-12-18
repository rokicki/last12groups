import Class21.Vertex
/-!
The full counting argument, parameterized by the three finite checks.
-/
namespace Class21
open List
variable {T : Type}

theorem perm_of_inverse {f g : T → T} {l : List T}
    (nd : l.Nodup) (full : ∀ x, x ∈ l)
    (h : ∀ x, g (f x) = x) (k : ∀ x, f (g x) = x) : (l.map f).Perm l := by
  have d : (l.map f).Nodup := Pairwise.map f
    (fun x y ne eq => ne (by rw [← h x,eq,h])) nd
  exact (perm_ext_iff_of_nodup d nd).mpr (fun x =>
    ⟨fun _ => full x, fun _ => mem_map.mpr ⟨_,full _,k x⟩⟩)

namespace Surface
variable (r : Surface T) (w : Prices)

theorem edges (hp : EdgeProof w) :
    sumAt (r.cost w) r.Z.flatten + 3*r.Z.flatten.length ≤ sumAt (r.rent w) r.Z.flatten := by
  have q := perm_of_inverse r.nd r.full r.mate_mate r.mate_mate
  have g := sum_bound r.Z.flatten (fun x => r.cost w x + r.cost w (r.mate x) + 6)
    (fun x => r.rent w x + r.rent w (r.mate x)) (fun x _ => r.price w hp x)
  rw [sum_add,sum_add,sum_add,sum_const,sum_reindex q,sum_reindex q] at g
  omega

theorem faces (hp : FaceProof w) :
    5*sumAt (r.rent w) r.Z.flatten ≤ 39*r.Z.flatten.length := by
  have q := perm_of_inverse r.nd r.full r.GF r.FG
  let f := r.rent w
  have g := sum_bound r.Z.flatten (r.total5 w) (fun _ => 39)
    (fun x _ => r.each_face w hp x)
  have a := sum_reindex q f
  have b := sum_reindex q (fun x => f (r.F x))
  have c := sum_reindex q (fun x => f (r.F (r.F x)))
  have d := sum_reindex q (fun x => f (r.F (r.F (r.F x))))
  unfold total5 at g
  rw [sum_add,sum_add,sum_add,sum_add,sum_const] at g
  unfold f at a b c d
  omega

include r in
theorem impossible (ep : EdgeProof w) (fp : FaceProof w) {p} (vp : VertexProof w p) :
    False := by
  have a := r.edges w ep
  have b := r.faces w fp
  have c := r.total_vertices w p vp
  have d := r.gap
  omega

end Surface

theorem consistency {w : Prices} {p : Data}
    (ep : EdgeProof w) (fp : FaceProof w) (vp : VertexProof w p) : Consistent := by
  intro n h
  by_cases z : n=0
  · exact z
  obtain ⟨u,P,Q,q⟩ := from_join h
  obtain ⟨_,_,d,nf⟩ := reduce q
  obtain ⟨A,⟨a⟩⟩ := has_raw d nf z
  obtain ⟨b⟩ := a.surface
  exact (b.impossible w ep fp vp).elim

end Class21
