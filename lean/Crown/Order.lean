import Crown.Tile
/-! Encoding rows of the original map as directed cycles. -/
namespace Crown.Frame
open List Col
open Class12 (D Row Rows Paint par par_perm Integral Exact roll roll_perm
  Motion Rotates Rotations on_set injective_on map_extends nodup_cons_parts
  row_sub allperm par_point par_map par_xor par_agree)
variable {d : Job} {F : Frame d} {u : F.Names} {P Q : Rows} {r s : Row} {n : Int}

namespace Loop
open Net
variable {X V : Paint} {b : Bool} {L : Loop} {K : Loops}

def order (b : Bool) (r : Row) := if b then r.map outs else back (r.map outs)
def faces (P Q : Rows) := P.map (order true) ++ Q.map (order false)

theorem closed_back {α} {f : Ray -> α} : Closed f (back L) ↔ Closed f L := by
  simp only [Closed,path_back]

theorem positive_edges (r : Row) : edges (r.map outs) = r := by
  simp [edges,map_map,Function.comp_def,outs]

theorem order_perm (b : Bool) (r : Row) :
    (order b r).Perm (r.map (fun i => (i,b))) := by
  cases b
  · have h := back_perm (r.map outs)
    rwa [map_map] at h
  · exact .refl _

theorem order_par (b : Bool) (r : Row) (X : Paint) :
    par X (edges (order b r)) = par X r := by
  cases b <;> simp [order,positive_edges,par_perm (reverse_perm _) X]

theorem order_closed {α} (f : Ray -> α) (b : Bool) (len : r.length = 3) :
    Closed f (order b r) ↔ r.map (fun i => f (ins i)) = roll (r.map (fun i => f (outs i))) := by
  obtain _|⟨i,_|⟨j,_|⟨k,r⟩⟩⟩ := r <;> simp at len
  subst r
  cases b
  · rw [show order false [i,j,k] = back ([i,j,k].map outs) from rfl,closed_back]
    simp [roll,rev_out]
  · simp [order,roll,rev_out]
where
  rev_out (i : D) : (outs i).rev = ins i := rfl

theorem order_integral (b : Bool) (len : r.length = 3) (X V : Paint) :
    Closed (atRay X V) (order b r) ↔ Integral X V r := by
  rw [order_closed _ _ len,Class12.roll_map]
  exact eq_comm

theorem ordered_plan (p : ∀ r ∈ P, r.length = 3) (q : ∀ r ∈ Q, r.length = 3) :
    Plan (faces P Q) ↔ Exact P Q := by
  have c (X) : Clear (faces P Q) X ↔ Flat P X ∧ Flat Q X := by
    simp only [Clear,faces,Flat,forall_mem_append,forall_mem_map,order_par]
  have k (X V) : Fills (faces P Q) X V ↔
      (∀ r ∈ P, Integral X V r) ∧ ∀ r ∈ Q, Integral X V r := by
    simp only [Fills,faces,forall_mem_append,forall_mem_map]
    exact and_congr
      (forall_congr' fun r => forall_congr' fun h => order_integral _ (p _ h) _ _)
      (forall_congr' fun r => forall_congr' fun h => order_integral _ (q _ h) _ _)
  simp only [Plan,c,k,Exact,Flat,and_imp]

theorem ordered_tags (S : Site F) (p : ∀ r ∈ P, r.length = 3)
    (q : ∀ r ∈ Q, r.length = 3) (g : ∀ l ∈ faces P Q, Closed S.tag l) :
    Tagged P Q (fun i => S.tag (outs i)) (fun i => S.tag (ins i)) := by
  intro r m
  rcases mem_append.mp m with h|h
  · exact (order_closed _ true (p r h)).mp (g _ (mem_append_left _ (mem_map_of_mem h)))
  · exact (order_closed _ false (q r h)).mp (g _ (mem_append_right _ (mem_map_of_mem h)))

end Loop
end Crown.Frame
