import Crown.Adjust
/-! Counting at edges, triangles and vertices. -/
namespace Crown.Frame
open List Col
open Class12 (D Row Rows Paint par par_perm Integral Exact roll roll_perm
  Motion Rotates Rotations on_set injective_on map_extends nodup_cons_parts
  row_sub allperm par_point par_map par_xor par_agree)
variable {d : Job} {F : Frame d} {u : F.Names} {P Q : Rows} {r s : Row} {n : Int}

namespace Net
variable {T : Net F} {i j : D}
variable {a b c : Ray}

theorem rev_perm (T : Net F) : (T.rays.map Ray.rev).Perm T.rays := by
  rw [rays,map_append,map_map,map_map]
  exact perm_append_comm

theorem spin_perm (T : Net F) : (T.rays.map T.spin).Perm T.rays := by
  have k (L : Rows) (s : L ⊆ T.Z) :
      ((L.map T.fan).flatten.map T.spin).Perm (L.map T.fan).flatten := by
    induction L with
    | nil => exact .nil
    | cons r L ih =>
      have e := s (a:=r) mem_cons_self
      rw [map_cons,flatten_cons,map_append,fan_rotate e]
      exact (roll_perm _).append (ih (fun _ k => s (mem_cons_of_mem r k)))
  exact (T.all_fans.symm.map _).trans ((k _ (fun _ h => h)).trans T.all_fans)

theorem side_perm (T : Net F) : (T.rays.map T.side).Perm T.rays := by
  have h := (T.spin_perm.map Ray.rev).trans T.rev_perm
  rwa [map_map] at h

def total (T : Net F) (f : Ray -> Int) := (T.rays.map f).sum

theorem total_comp {g : Ray -> Ray} (p : (T.rays.map g).Perm T.rays) (f : Ray -> Int) :
    T.total (fun a => f (g a)) = T.total f := by
  have t := sum_eq (p.map f)
  rwa [map_map] at t

theorem total_eq {f g : Ray -> Int} (h : ∀ a, T.ok a -> f a = g a) :
    T.total f = T.total g := by
  unfold total
  rw [map_inj_left.mpr (show ∀ a ∈ T.rays, f a = g a from fun a h0 => h a (in_rays.mp h0))]

theorem total_add (T : Net F) (f g : Ray -> Int) :
    T.total (fun i => f i + g i) = T.total f + T.total g := sum_plus _ _ _

theorem total_sub (T : Net F) (f g : Ray -> Int) :
    T.total (fun i => f i - g i) = T.total f - T.total g := sum_minus _ _ _

theorem total_rev (T : Net F) (f : Ray -> Int) :
    T.total (fun a => f a.rev) = T.total f := total_comp T.rev_perm f

theorem total_spin (T : Net F) (f : Ray -> Int) :
    T.total (fun a => f (T.spin a)) = T.total f := total_comp T.spin_perm f

theorem total_side (T : Net F) (f : Ray -> Int) :
    T.total (fun a => f (T.side a)) = T.total f := total_comp T.side_perm f

theorem total_twice (T : Net F) (f : Ray -> Int) :
    T.total (fun a => f (T.spin (T.spin a))) = T.total f :=
  (T.total_spin (fun a => f (T.spin a))).trans (T.total_spin f)

theorem total_side2 (T : Net F) (f : Ray -> Int) :
    T.total (fun a => f (T.side (T.side a))) = T.total f :=
  (T.total_side (fun a => f (T.side a))).trans (T.total_side f)

theorem total_vertices (T : Net F) (f : Ray -> Int) :
    T.total f = (T.Z.map (fun r => ((T.fan r).map f).sum)).sum := by
  have h := sum_sets T.fans f
  rw [sum_eq (T.all_fans.map f),fans,map_map] at h
  exact h.symm

theorem total_triangles (T : Net F) (f : Ray -> Int)
    (h : ∀ a, T.ok a -> f (T.side a) = f a) :
    T.total f = 3 * T.total (fun a => if T.base a = x then f a else 0) := by
  let g := fun a => if T.base a = x then f a else 0
  have eq : T.total f = T.total (fun a => g a + g (T.side a) + g (T.side (T.side a))) := by
    apply total_eq
    intro a ha
    simp only [g,corner ha,side_base ha,across,h _ ha.side,h _ ha]
    cases T.base a <;> cases a.2 <;> simp [succ,pred]
  rw [total_add,total_add,T.total_side g,T.total_side2 g] at eq
  change _ = 3 * T.total g
  omega

end Net
end Crown.Frame
