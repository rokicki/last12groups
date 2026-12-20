import Crown.Part
/-! The new rows renumber the rays of each sign separately. -/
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

def relabel (π : Ray -> Ray) (h : Bool) (i : D) := (π (i,h)).1
def newRows (π : Ray -> Ray) (h : Bool) (P : Rows) :=
  P.map (List.map (relabel π h))

theorem recode (dir : ∀ a, (π a).2 = a.2) (h : Bool) (i : D) :
    (relabel π h i,h) = π (i,h) :=
  Prod.ext rfl (dir (i,h)).symm

theorem new_order (dir : ∀ a, (π a).2 = a.2) (h : Bool) (r : Row) :
    order h (r.map (relabel π h)) = (order h r).map π := by
  cases h
  · rw [show order false (r.map (relabel π false)) =
        (r.reverse.map (fun i => (relabel π false i,false))) by
      simp [order,Loop.back,map_map,Function.comp_def,outs,Ray.rev]]
    have e : order false r = r.reverse.map ins := by
      simp [order,Loop.back,map_map,Function.comp_def,outs,ins,Ray.rev]
    rw [e,map_map]
    exact map_inj_left.mpr fun i _ => recode dir _ i
  · simp only [order,↓reduceIte,map_map]
    exact map_inj_left.mpr fun i _ => recode dir _ i

theorem new_faces (T : Net F) (dir : ∀ a, (π a).2 = a.2) :
    faces (newRows π true T.P) (newRows π false T.Q) = T.shifted π := by
  simp only [faces,newRows,shifted,map_append,map_map]
  apply congr (congrArg List.append (map_inj_left.mpr ?_))
  · exact map_inj_left.mpr fun i _ => new_order dir false i
  · exact fun i _ => new_order dir true i

theorem flat_map (K : Loops) (π : Ray -> Ray) :
    (K.map (List.map π)).flatten = K.flatten.map π := by
  induction K <;> simp_all

theorem new_data (T : Net F) (e : ∀ c, T.u (π c).1 = T.u c.1) (p : Bool) (r : Row) :
    (r.map (relabel π p)).map T.u = r.map T.u := by
  rw [map_map]
  exact map_inj_left.mpr fun i _ => e (i,p)

theorem recalc (T : Net F) (e : ∀ c, T.u (π c).1 = T.u c.1) (f : Rate) :
    account T.u (newRows π true T.P) (newRows π false T.Q) f = account T.u T.P T.Q f := by
  simp only [account,charge,newRows,map_map,Function.comp_def,new_data T e]

namespace Sector
variable (g : T.Sector a b L)
include g
theorem shifted_perm :
    (T.shifted (exchange a b)).flatten.Perm T.rays := by
  rw [shifted,flat_map]
  exact ((faces_net T).map _).trans g.perm

theorem shifted_complete : Complete (T.shifted (exchange a b)) := by
  have k := (complete_net T).solid.reorder (faces_net T)
  exact ⟨k.reorder g.shifted_perm.symm,g.plan⟩

theorem new_minimal :
    Minimal T.u (newRows (exchange a b) true T.P) (newRows (exchange a b) false T.Q) T.n := by
  have e (p : Bool) (P : Rows) (h : ∀ r ∈ P, F.Face T.u r) :
      ∀ r ∈ newRows (exchange a b) p P, F.Face T.u r := by
    intro r m
    obtain ⟨k,u,rfl⟩ := mem_map.mp m
    unfold Face
    rw [new_data T g.same_data]
    exact h _ u
  have p := e true _ T.m.pos
  have q := e false _ T.m.neg
  have k := g.shifted_complete
  rw [<-new_faces T g.dir] at k
  have y := pair_order k.solid
  have z := (ordered_plan (fun r m => (p r m).len) (fun r m => (q r m).len)).mp k.plan
  have b := account_eq (recalc T g.same_data)
  exact ⟨⟨p,q,y.1,y.2,z,b.1.trans T.m.value⟩,T.m.nonzero,by rw [b.2];exact T.m.small⟩

end Sector

end Net
end Crown.Frame
