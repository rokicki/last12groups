import Crown.Sector
/-! The ray set of one side of a split supplies a gradient which
distinguishes the two spokes. -/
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
variable {X V : Paint} {π : Ray -> Ray}

variable {L M : Loop} {k : Nat} {U : Net F}

namespace Sector
variable (g : T.Sector a b L)
include g

theorem stays (h : T.ok c) : T.exchangedSpin a b c ∈ a::L ↔ c ∈ a::L := by
  have k : ((a::L).map (T.exchangedSpin a b)).Perm (a::L) :=
    g.roll_left.symm ▸ roll_perm _
  constructor
  · intro m
    obtain ⟨u,v,t⟩ := mem_map.mp (k.symm.subset m)
    exact (g.inj (g.inside _ v).1 h t) ▸ v
  · exact fun m => k.subset (mem_map_of_mem m)

theorem side_bits : T.Seated (exchange a b) (fun c => decide (c ∈ a::L)) := by
  intro c h
  have k := g.stays (g.good c h)
  rw [exchangedSpin,exchange_undo] at k
  exact decide_eq_decide.mpr k.symm

theorem no_ends : a.rev ∉ a::L ∧ b.rev ∉ a::L := by
  constructor
  · exact fun m => (distinct_base g.left).symm (g.inside _ m).2
  · exact fun m => (distinct_base g.right).symm ((g.inside _ m).2.trans g.same)

theorem plan : Plan (T.shifted (exchange a b)) := by
  apply exchange_plan g.left g.right g.same g.side_bits
  rw [gradient_symm,gradient_symm,decide_eq_true mem_cons_self,decide_eq_false g.no_ends.1,
    decide_eq_false g.no_ends.2,decide_eq_false g.out]
  decide

theorem id_col : T.start a.1 = T.start b.1 := by
  have k := same_origin g.left g.right g.same
  rw [base,base,g.faces] at k
  split at k
  · exact k
  · exact incoming k

theorem id_edge : T.u a.1 = T.u b.1 := Prod.ext g.id_col g.midpoint

theorem same_data (c : Ray) : T.u (exchange a b c).1 = T.u c.1 :=
  exchange_preserves (f:=fun t => T.u t.1) g.id_edge c

theorem dir (c : Ray) : (exchange a b c).2 = c.2 :=
  exchange_preserves (f:=Prod.snd) (congrArg Bool.not g.faces) c

theorem perm : (T.rays.map (exchange a b)).Perm T.rays := by
  have nd := nd_image (f:=exchange a b) T.rays_nd
    (fun i _ j _ h => by
      have z := congrArg (exchange a b) h
      rwa [exchange_undo,exchange_undo] at z)
  apply (perm_ext_iff_of_nodup nd T.rays_nd).mpr
  intro c
  constructor
  · intro k
    obtain ⟨r,h,rfl⟩ := mem_map.mp k
    exact in_rays.mpr (g.good r (in_rays.mp h))
  · intro k
    exact mem_map.mpr ⟨_,in_rays.mpr (g.good c (in_rays.mp k)),exchange_undo _ _ _⟩

end Sector

end Net
end Crown.Frame
