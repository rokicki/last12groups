import Crown.Link

/-! A lower bound on the number of sectors at a vertex with nonzero sum. -/
namespace Crown.Frame
open List Col
open Class12 (D Row Rows Paint par par_perm Integral Exact roll roll_perm
  Motion Rotates Rotations on_set injective_on map_extends nodup_cons_parts
  row_sub allperm par_point par_map par_xor par_agree)
variable {d : Job} {F : Frame d} {u : F.Names} {P Q : Rows} {r s : Row} {n : Int}

namespace Net
variable {T : Net F} {i j : D}

def width (d : Job) : Int := if d = .C1 then 5 else 4

theorem span (d : Job) (s t : Ink) (c : Col) :
    -width d ≤ entry d s c - entry d t c ∧
    entry d s c - entry d t c ≤ width d := by
  cases d <;> cases s <;> cases t <;> cases c <;> decide

theorem estimate (T : Net F) (r : Row) :
    -(width d * r.length) ≤ (r.map T.delta).sum ∧
      (r.map T.delta).sum ≤ width d * r.length := by
  induction r with
  | nil => simp
  | cons e r ih =>
    rw [length_cons,Int.natCast_add,Int.natCast_one,Int.mul_add,Int.mul_one,map_cons,sum_cons]
    have h : -width d ≤ T.delta e ∧ T.delta e ≤ width d := span _ _ _ _
    omega

theorem zero_or_long (h : r ∈ T.Z) :
    (r.map T.delta).sum = 0 ∨ (if d=.C1 then 92 else 26) ≤ deg r := by
  have h0 := T.rot.full r h
  have z := estimate T r
  have p := period h (head_mem h0)
  unfold deg
  cases d <;> simp only [width,reduceCtorEq,↓reduceIte] at z p ⊢ <;> omega

theorem moved (e : i ∈ T.E) : T.v i ≠ i := by
  intro h
  have pq := pv e
  rw [h] at pq
  have t := (basic e).2.2.2
  rw [pq,(other e).2.2.2] at t
  exact unequal e (T.hf.unique t.symm)

theorem four (h : r ∈ T.Z) : 4 ≤ deg r := by
  have h0 := T.rot.full r h
  have t := T.rot.vert r h
  match r with
  | [] => exact absurd rfl h0
  | [e] =>
    have l : T.v e = e := (List.cons.inj t).1
    exact absurd l (moved (mem h (by simp)))
  | _::_::_ => simp [deg]; omega

end Net
end Crown.Frame
