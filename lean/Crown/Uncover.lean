import Crown.Hole
/-! Expose the new boundary after removing one of the original triangles. -/
namespace Crown.Frame
open List Col
open Class12 (D Row Rows Paint par par_perm Integral Exact roll roll_perm
  Motion Rotates Rotations on_set injective_on map_extends nodup_cons_parts
  row_sub allperm par_point par_map par_xor par_agree)
variable {d : Job} {F : Frame d} {u : F.Names} {P Q : Rows} {r s : Row} {n : Int}

namespace Net
variable {T : Net F} {i j : D}
variable {a b c : Ray}

open Tile Loop
variable {A B : List Tile} {t : Tile}

variable {L M N : Loop} {f : Account} {R W : List Port} {A₀ B₀ C₀ : Port}

noncomputable section
def port (T : Net F) (a : Ray) : Port :=
  ⟨T.base a, T.home a, load d a.2 (T.base a) (T.ink a)⟩

theorem port_face (ha : T.ok a) :
    T.site.Rim ((T.cell a).loop.map T.port) (T.cell a).loop := by
  have g := cell_good ha
  have z (e : Ray) : T.site.Fits (T.port e) e := ⟨rfl,rfl⟩
  refine ⟨z _,z _,?_,z _,?_,g.edge3⟩
  · change T.site.Join a (T.side (T.side a))
      (load d _ _ (T.ink (T.side (T.side a))))
    rw [side_ink ha.side,side_ink ha]
    exact g.edge1
  · change T.site.Join (T.side (T.side a)) (T.side a) (load d _ _ (T.ink (T.side a)))
    rw [side_ink ha]
    exact g.edge2

theorem Hole.seed (ha : T.ok a) :
    T.Hole ((T.cell a).loop.map T.port) (T.cell a).loop (fun k => k a.2 (T.ink a))
      ((T.cell a).loop.map T.home) := by
  have b : a ∈ (loops T.collection).flatten := by
    rw [arranged_loops]
    exact (faces_net T).symm.subset (in_rays.mpr ha)
  obtain ⟨t,J,p,u,_⟩ := find_tile T.originals b
  have g := forall_mem_cons.mp ((allperm p).mp T.originals)
  have h : Complete (loops T.collection) := by rw [arranged_loops]; exact complete_net T
  refine ⟨J,g.2,u.complete (h.reorder (p.map loop)),port_face ha,?_,?_⟩
  · intro k
    rw [<-collection_price,ledger_perm p,ledger_cons,<-u.worth g.1.good k]
    rfl
  · have e : T.heap.Perm (foot T.site T.collection) := by
      rw [foot,arranged_loops]
      exact (faces_net T).symm.map _
    refine (e.trans (foot_perm T.site p)).trans ?_
    rw [foot_cons]
    exact (u.perm.symm.map _).append_right _

theorem Outside.grow {J : List Tile} {w : Tile} (m : M ≠ [])
    (h : T.Outside R (M++N) f P (t::J)) (g : Turns w t)
    (l : w.loop = L++Loop.back M) (r : T.site.Rim W (L++N)) :
    T.Hole W (L++N) (enter w.pos w.ink f) (w.loop.map T.home ++ P) := by
  have z := forall_mem_cons.mp h.real
  have s := g.complete (h.full.reorder (Perm.swap _ _ _))
  rw [l] at s
  refine ⟨J,z.2,s.merge m,r,?_,?_⟩
  · intro k
    rw [h.spent,ledger_cons,<-g.worth z.1.good k,enter,costOf]
    omega
  · have q := h.counted
    rw [foot_cons,<-append_assoc] at q
    exact q.trans (((Perm.refl P).append (g.perm.symm.map T.home)).trans
      perm_append_comm |>.append_right _)

end

end Net
end Crown.Frame
