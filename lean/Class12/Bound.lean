import Class12.Euler
import Class12.Expansion
import Class12.Tags
import Class12.Costs

/-!
Sum by vertices for the lower bound, then by the two incident faces for
the upper bound. The same total would force two incompatible inequalities
for the number of vertex cycles.
-/
namespace Class12
open List

def relRes (a b : L) : Res :=
  ⟨(b.val / 4 + 6 - a.val / 4) % 6,Nat.mod_lt _ (by decide)⟩

theorem rel_zero : ∀ a, relRes a a = 0 := by decide

set_option maxHeartbeats 2000000 in
theorem rel_step : ∀ (m : Bool) (a b : L) (i j : Slot),
    (relRes a (inc b (jump m j))).val =
      ((relRes a (inc b (jump m i))).val + turn m j + 6 - turn m i) % 6 := by
  decide +kernel

theorem sum_add (l : Row) (f g : D → Nat) :
    (l.map (fun e => f e + g e)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons e l ih => simp only [map_cons,sum_cons,ih]; omega

theorem sum_bound (l : Row) (f g : D → Nat) (h : ∀ e ∈ l, f e ≤ g e) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons e l ih =>
    rw [forall_mem_cons] at h
    simp only [map_cons,sum_cons]
    exact Nat.add_le_add h.1 (ih h.2)

theorem count_edges {P : Rows} (h : ∀ z ∈ P, Square z) : P.flatten.length = 4 * P.length := by
  induction P with
  | nil => rfl
  | cons z P ih =>
    rw [forall_mem_cons] at h
    obtain ⟨a,b,c,d,rfl,_⟩ := square_form h.1
    rw [flatten_cons,length_append,ih h.2,length_cons]
    simp only [length_cons,length_nil]
    omega

namespace Marked
variable {P Q : Rows} {B : Row} {m : Bool} {r : Rotations P (B::Q)} {f : Frame m r}
    (t : Marked f)

def start (e : D) : Nat := initCost m (t.i e) (t.j e)
def finish (e : D) : Nat := termCost m (t.i e) (t.j e)

def charges : Charges m P.flatten r.v where
  i := t.i
  j := t.j
  diffVal := fun a e => relRes (r.p a).1 (r.p e).1
  cost := fun e => t.finish e + t.start (r.q e)
  single := by
    intro e he fix
    have link := r.link e he
    rw [fix] at link
    unfold finish start
    rw [(t.right e he).2.1,← link,(t.left e he).2.1]
    exact fixed_bound m _ _ (t.allowed he) ((t.left _ he).2.2.mpr fix)
  step := by
    intro e he ne
    have no : ¬first (t.i e) := fun h => ne ((t.left _ he).2.2.mp h)
    unfold finish start across along
    rw [ite_eq_right no,(t.right _ he).2.1,← r.link _ he,(t.left _ (on_set r.pv he)).2.1]
  zero := fun _ => rel_zero _
  change := by
    intro a e he
    apply Fin.ext
    rw [r.link e he,(f.right e he).2,(f.left e he).2]
    simp only [delta,(t.left e he).1,(t.right e he).1]
    exact rel_step _ _ _ _ _

theorem upper :
    (P.flatten.map t.charges.cost).sum ≤ 12 * P.length + (6 * B.length + 12 * Q.length) := by
  have h := sum_bound P.flatten (fun e => t.finish e + t.start e)
    (fun e => budget (t.i e) + budget (t.j e)) (by
      intro e he
      rw [Nat.add_comm]
      exact budget_bound _ _ _ (t.allowed he))
  rw [sum_add,sum_add] at h
  change (P.flatten.map (fun e => t.finish e + (t.start ∘ r.q) e)).sum ≤ _
  rw [sum_add,← map_map,permNat r.pq]
  rw [← t.pos,← t.neg]
  exact h

include t in
theorem bound :
    12 * r.Z.length ≤ 12 * P.length + (6 * B.length + 12 * Q.length) := by
  have d := r.vertices.nodup_iff.mpr r.distinct
  have low := t.charges.total r.Z d r.vertices.subset r.full r.vert
  rw [permNat r.vertices] at low
  exact Nat.le_trans low t.upper
end Marked

theorem no_diagram {W P Q B} {m : Bool} (d : Diagram W P Q B)
    (nf : NoFold P Q) (bd : Boundary m W) : False := by
  have ne : B ≠ [] := fun h => bd.1 (by rw [← d.rim,h]; rfl)
  obtain ⟨r⟩ := rotations (P := P) (R := B::Q) d.pair d.distinct
  obtain ⟨f⟩ := frame d nf bd r
  obtain ⟨t⟩ := marking f d.pos d.neg
  have low := euler r d.planar ne
  have high := t.bound
  have pairs := d.pair.length_eq
  rw [length_append] at pairs
  have p := count_edges d.pos
  have q := count_edges d.neg
  omega

theorem nontrivial {W : List L} {m : Bool} (bd : Boundary m W) : ¬ Join [] W := by
  intro h
  obtain ⟨_,_,_,d⟩ := diagram_of_join h
  obtain ⟨_,_,_,d',nf⟩ := reduce d
  exact no_diagram d' nf bd

end Class12
