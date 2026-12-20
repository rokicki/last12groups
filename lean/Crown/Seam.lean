import Crown.Solid

/-! Removing and inserting a common chain. -/
namespace Crown.Frame
open List Col
open Class12 (D Row Rows Paint par par_perm Integral Exact roll roll_perm
  Motion Rotates Rotations on_set injective_on map_extends nodup_cons_parts
  row_sub allperm par_point par_map par_xor par_agree)
variable {d : Job} {F : Frame d} {u : F.Names} {P Q : Rows} {r s : Row} {n : Int}

namespace Loop
variable {α : Type} {a b c : Ray} {L M N : Loop} {K J : Loops}
variable {X V : Paint} {f : Ray -> α} {v w : α}

theorem split_flat (L M N : Loop) (K : Loops) :
    ((L ++ back M)::(M ++ N)::K : Loops).flatten.Perm
      ((M ++ back M) ++ ((L++N)::K : Loops).flatten) := by
  have h : (L ++ (back M ++ M)).Perm ((M ++ back M) ++ L) :=
    (perm_append_comm.trans (perm_append_comm.append_right _))
  simpa only [flatten_cons,append_assoc] using h.append_right (N ++ K.flatten)

theorem Complete.split (g : Complete ((L++N)::K)) (f : Fresh M ((L++N)::K)) :
    Complete ((L++back M)::(M++N)::K) :=
  ⟨((both M _).mpr ⟨g.solid,f⟩).reorder (split_flat L M N K).symm,split_plan f g.plan⟩

theorem Complete.merge (g : Complete ((L++back M)::(M++N)::K)) (m : M ≠ []) :
    Complete ((L++N)::K) :=
  let t := (both _ _).mp (g.solid.reorder (split_flat L M N K))
  ⟨t.1,merge_plan t.2 m g.plan⟩

theorem apart (K : Loops) (i : D) : (∀ r ∈ K, i ∉ edges r) ↔ i ∉ edges K.flatten := by
  constructor
  · intro h m
    obtain ⟨a,b,rfl⟩ := mem_map.mp m
    obtain ⟨l,t,k⟩ := mem_flatten.mp b
    exact h l t (mem_map_of_mem k)
  · intro h r k m
    obtain ⟨a,b,rfl⟩ := mem_map.mp m
    exact h (mem_map_of_mem (mem_flatten.mpr ⟨_,k,b⟩))

def unused (K : Loops) (i : D) := i ∉ edges K.flatten

theorem spare (K : Loops) (s t : Bool) :
    ∃ i j : D, Fresh [(i,s),(j,t)] K := by
  let E := edges K.flatten
  have b : ∃ n : Nat, ∀ i ∈ E, i.2 < n := by
    generalize E = L
    clear E
    induction L with
    | nil => exact ⟨0,by simp⟩
    | cons i L ih =>
      obtain ⟨n,h⟩ := ih
      exact ⟨n+i.2+1,forall_mem_cons.mpr ⟨by omega,fun j l => by have := h j l;omega⟩⟩
  obtain ⟨n,z⟩ := b
  have v : ∀ i : Fin 24, ∀ r ∈ K, (i,n) ∉ edges r :=
    fun i => (apart K _).mpr (fun e => Nat.lt_irrefl _ (z _ e))
  refine ⟨(0,n),(1,n),?_,?_⟩
  · simp
  · simp only [edges_cons,edges_nil,forall_mem_cons,not_mem_nil,false_implies,implies_true,
      and_true]
    exact ⟨v _,v _⟩

theorem spare_one (K : Loops) (s : Bool) : ∃ i : D, Fresh [(i,s)] K := by
  obtain ⟨i,_,_,z⟩ := spare K s s
  exact ⟨i,by simp,fun j m => z j (by simp at m;rw [m];simp)⟩

end Loop
end Crown.Frame
