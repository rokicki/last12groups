import Crown.Octahedron
/-! Potentials through a change of the pairing of opposite rays. -/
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

variable {α : Type} {π : Ray -> Ray} {f : Ray -> α} {X V : Paint} {K : Loops}

def shifted (T : Net F) (π : Ray -> Ray) := (faces T.P T.Q).map (List.map π)
def Seated (T : Net F) (π : Ray -> Ray) (f : Ray -> α) :=
  ∀ a, T.ok a -> f (π a) = f (π (T.side a)).rev

theorem seated (T : Net F) (π : Ray -> Ray) (f : Ray -> α) :
    T.Seated π f ↔ ∀ l ∈ T.shifted π, Closed f l := by
  rw [shifted,<-arranged_loops,loops,map_map]
  simp only [forall_mem_map,Function.comp_apply]
  constructor
  · intro h t m
    obtain ⟨k,e⟩ := T.originals t m
    rw [e]
    simp only [cell,loop,map_cons,map_nil,Loop.start,path_cons,path_nil]
    have y := h _ k.side.side
    rw [third k] at y
    exact ⟨y.symm,
      (h _ k.side).symm,(h _ k).symm⟩
  · intro h a ha
    have m : a ∈ (loops T.collection).flatten := by
      rw [arranged_loops]
      exact (faces_net T).symm.subset (in_rays.mpr ha)
    obtain ⟨l,v0,p⟩ := mem_flatten.mp m
    obtain ⟨t,k,rfl⟩ := mem_map.mp v0
    have v := h t k
    rw [(T.originals _ k).2] at p v
    simp only [cell,loop,map_cons,map_nil,Loop.start,path_cons,path_nil] at v
    simp only [cell,loop,mem_cons,not_mem_nil,or_false] at p
    rcases p with rfl|rfl|rfl
    · exact v.2.2.symm
    · rw [third (T.originals _ k).1];exact v.1.symm
    · exact v.2.1.symm

theorem seats_flat (s : T.Seated π (atRay X V)) : Clear (T.shifted π) X := by
  intro l m
  obtain ⟨b,h⟩ := (seated _ _ _).mp s l m
  have t := ends_bit h
  cases b <;> simpa using t

theorem seats_original (t : Fills (faces T.P T.Q) X V) :
    ∀ a, T.ok a -> atRay X V a = atRay X V (T.spin a) := by
  have k : T.Seated id (atRay X V) := (seated T id _).mpr (by simpa [shifted,Fills] using t)
  intro a ha
  simpa using k a ha

theorem same_bit (ha : T.ok a) (hb : T.ok b) (same : T.home b = T.home a)
    (p : Fills (faces T.P T.Q) X V) : atRay X V b = atRay X V a :=
  propagate (fan_rotate ha.here.1) (p:=fun w => atRay X V w = atRay X V a)
    (fun j h t => (seats_original p j (fan_ok ha.here.1 h)).symm.trans t)
    ha.here.2 rfl _ (from_home hb same)

end Net
end Crown.Frame
