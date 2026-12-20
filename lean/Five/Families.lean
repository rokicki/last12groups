import Five.Separate

/-! Split the vertex list into disjoint selected groups and
individual vertices. No choice of coordinates is required on the
individual vertices until after this partition. -/
namespace Crown.Frame
open List Col
open Class12 (D Row Rows Paint par par_perm Integral Exact roll roll_perm
  Motion Rotates Rotations on_set injective_on map_extends nodup_cons_parts
  row_sub allperm par_point par_map par_xor par_agree)
variable {F : Frame .C5} {u : F.Names} {P Q : Rows} {r s : Row} {n : Int}

namespace Net
variable {T : Net F} {i j : D}
variable {a b c : Ray}

noncomputable section
open Classical

open Sight
variable {i0 : Col}
variable {sense : Bool} {axis : Col}

variable {k : Nat} {w : List Nat}

variable {i : Col} {h : Bool} {B : Bans}


variable {m : Catalog}

def ungrouped (T : Net F) (r : Row) :=
  r ∈ T.Z ∧ ∀ a, T.ok a → T.home a = r → a.2=true → ∀ dir, T.role dir a = 0

theorem list_hubs (T : Net F) :
    ∃ l : List Hub, l.Nodup ∧ ∀ h, h ∈ l ↔ T.IsHub h := by
  let s := T.rays.flatMap fun a => signs.flatMap fun dir => signs.map (Hub.mk a dir)
  obtain ⟨l,n,e⟩ := unique_list (s.filter (fun h => decide (T.IsHub h)))
  refine ⟨l,n,fun h => ?_⟩
  rw [e,mem_filter,decide_eq_true_eq]
  refine ⟨And.right,fun p => ⟨?_,p⟩⟩
  exact over_cases (in_rays.mpr p.fst.1) (over_cases (in_signs h.dir)
    (mem_map.mpr ⟨_,in_signs h.full,rfl⟩))

theorem family (T : Net F) (c : listTest m) (k : braceTest m) :
    ∃ l : List Hub, ∃ s : Rows,
      (∀ h ∈ l, T.IsHub h) ∧ (∀ r ∈ s, T.ungrouped r) ∧
      T.Z.Perm (l.flatMap T.houses ++ s) := by
  obtain ⟨l,n,e⟩ := T.list_hubs
  have v (h) (u : h ∈ l) := (e h).mp u
  have b : (l.flatMap T.houses).Nodup :=
    flat_nd n (fun h u => (v h u).houses_nd c k)
      (fun _ u _ w _ f j => (v _ u).common_house c k (v _ w) f j)
  have y : l.flatMap T.houses ⊆ T.Z := by
    intro r h
    obtain ⟨j,m,u⟩ := mem_flatMap.mp h
    exact (v _ m).houses_in c k u
  obtain ⟨s,p⟩ := pieces b y
  refine ⟨l,s,v,?_,p⟩
  intro r h
  have z : r ∈ T.Z := p.symm.subset (mem_append_right _ h)
  refine ⟨z,?_⟩
  intro a ha g f dir
  apply Classical.byContradiction
  intro bad
  obtain ⟨H,q,w⟩ := rect_covered ha f bad
  have u : r ∈ l.flatMap T.houses :=
    mem_flatMap.mpr ⟨H,(e H).mpr q,(in_houses _ _ _).mpr (Or.inl ⟨a,w,g⟩)⟩
  have nd := (p.map T.fan).flatten.nodup_iff.mp T.fans_nd
  rw [map_append,flatten_append,nodup_append] at nd
  have j := from_home ha g
  exact nd.2.2 a (mem_flatten.mpr ⟨_,mem_map_of_mem u,j⟩)
    a (mem_flatten.mpr ⟨_,mem_map_of_mem h,j⟩) rfl

end


end Net
end Crown.Frame
