import Class12.Cycles
import Class12.Distance

/-!
Turn the distance inequalities into a lower bound on the sum over
arbitrary vertex cycles. No restriction on repeated face types is needed.
-/
namespace Class12
open List

structure Charges (m : Bool) (A : Row) (v : Motion) where
  i : D → Tag
  j : D → Tag
  diffVal : D → D → Res
  cost : D → Nat
  single : ∀ e ∈ A, v e = e → cost e = 12
  step : ∀ e ∈ A, v e ≠ e → cost e = across m (i e) (j e) + along m (j e) (i (v e))
  zero : ∀ a, diffVal a a = 0
  change : ∀ a, ∀ e ∈ A, diffVal a (v e) = delta m (diffVal a e) (i e) (j e)

namespace Charges
variable {m : Bool} {A : Row} {v : Motion} (w : Charges m A v)

/-- After paying for the first pair of crossings the walk must still
    have a nonempty path back to its start. -/
theorem return_cost (a x : D) (t : Row) (sub : x::t ⊆ A)
    (nd : (x::t).Nodup) (fresh : a ∉ x::t) (seq : (x::t).map v = t ++ [a]) :
    posDist m (w.i a) (w.i x) (w.diffVal a x) ≤ ((x::t).map w.cost).sum := by
  induction t generalizing x with
  | nil =>
    have hx := sub (by simp : x ∈ [x])
    have fin : v x = a := by simpa using seq
    have ne : v x ≠ x := fun eq => fresh (by simp [← fin,eq])
    have h := terminal_crossing m (w.i a) (w.i x) (w.j x) (w.diffVal a x)
    rw [← w.change a x hx,fin,w.zero] at h
    rw [map_cons,sum_cons,w.step x hx ne,fin,map_nil,sum_nil,Nat.add_zero]
    exact Nat.le_trans h (Nat.add_le_add_left (finish_crossing m (w.i a) (w.j x)) _)
  | cons y t ih =>
    have hx := sub (by simp : x ∈ x::y::t)
    rw [map_cons,cons_append,cons.injEq] at seq
    rw [nodup_cons] at nd
    have ne : v x ≠ x := fun eq => nd.1 (by rw [← eq,seq.1]; simp)
    have sub' : y::t ⊆ A := fun _ h => sub (mem_cons_of_mem _ h)
    have rem := ih y sub' nd.2 (fun h => fresh (mem_cons_of_mem _ h)) seq.2
    have h := terminal_crossing m (w.i a) (w.i x) (w.j x) (w.diffVal a x)
    rw [← w.change a x hx,seq.1] at h
    have k := initial_crossing m (w.i a) (w.j x) (w.i y) (w.diffVal a y)
    rw [map_cons,sum_cons,w.step x hx ne,seq.1]
    omega

theorem cycle_cost (z : Row) (nz : z ≠ []) (sub : z ⊆ A)
    (nd : z.Nodup) (rot : z.map v = roll z) : 12 ≤ (z.map w.cost).sum := by
  obtain ⟨a,t,rfl⟩ := exists_cons_of_ne_nil nz
  have ha := sub (by simp : a ∈ a::t)
  cases t with
  | nil =>
    have fix : v a = a := by simpa [roll] using rot
    simp [w.single a ha fix]
  | cons x t =>
    rw [map_cons,roll,cons_append,cons.injEq] at rot
    rw [nodup_cons] at nd
    have ne : v a ≠ a := fun eq => nd.1 (by rw [← eq,rot.1]; simp)
    have sub' : x::t ⊆ A := fun _ h => sub (mem_cons_of_mem _ h)
    have g := w.return_cost a x t sub' nd.2 nd.1 rot.2
    have h := first_pair m (w.i a) (w.j a) (w.i x)
    have k := w.change a a ha
    rw [w.zero,rot.1] at k
    rw [k] at g
    rw [map_cons,sum_cons,w.step a ha ne,rot.1]
    omega

theorem total (Z : Rows) (nd : Z.flatten.Nodup) (sub : Z.flatten ⊆ A)
    (nz : ∀ z ∈ Z, z ≠ []) (rot : Rotates v Z) :
    12 * Z.length ≤ (Z.flatten.map w.cost).sum := by
  induction Z with
  | nil => simp
  | cons z Z ih =>
    have d := nodup_cons_parts nd
    rw [forall_mem_cons] at nz
    unfold Rotates at rot
    rw [forall_mem_cons] at rot
    have c := w.cycle_cost z nz.1 (fun _ h => sub (mem_append_left _ h)) d.1 rot.1
    have t := ih d.2.1 (fun _ h => sub (mem_append_right _ h)) nz.2 rot.2
    rw [length_cons,flatten_cons,map_append,sum_append]
    omega
end Charges

end Class12
