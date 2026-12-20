import Five.Brace

/-! Positions in a group are read from the center and the two
neighbors along its distinguished face. -/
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


def role (T : Net F) (dir : Bool) (a : Ray) := (T.actualLow dir a).kind

theorem role_one (p : T.Rect5 sense a) (q : T.Rect5 sense (T.lead sense a))
    (v : 8 ≤ T.val (T.trailEnd sense a)) : T.role sense a = 1 := by
  have f : (T.actualLow sense a).core = brick := p.2.2
  have k := (left_kind p.1 p.2.1 sense).mpr q
  have l := List.isEmpty_iff.mp ((right_blank p.1 sense).mpr v)
  rw [role,Low.kind,f,k,l];decide

theorem role_two (p : T.Rect5 sense a) (q : T.Rect5 sense (T.trailEnd sense a))
    (v : 8 ≤ T.val (T.lead sense a)) : T.role sense a = 2 := by
  have f : (T.actualLow sense a).core = brick := p.2.2
  have k := (right_kind p.1 p.2.1 sense).mpr q
  have l := List.isEmpty_iff.mp ((left_blank p.1 sense).mpr v)
  rw [role,Low.kind,f,k,l];decide

theorem role_three (p : T.Rect5 sense a) (q : T.Rect5 sense (T.lead sense a))
    (r : T.Rect5 sense (T.trailEnd sense a)) : T.role sense a = 3 := by
  have f : (T.actualLow sense a).core = brick := p.2.2
  have k := (left_kind p.1 p.2.1 sense).mpr q
  have l := (right_kind p.1 p.2.1 sense).mpr r
  rw [role,Low.kind,f,k,l];decide

theorem role_cases (ha : T.ok a) (e : a.2=true) (h : T.role sense a ≠ 0) :
    T.Rect5 sense a ∧
      ((T.Rect5 sense (T.lead sense a) ∧ 8 ≤ T.val (T.trailEnd sense a)) ∨
       (T.Rect5 sense (T.trailEnd sense a) ∧ 8 ≤ T.val (T.lead sense a)) ∨
       (T.Rect5 sense (T.lead sense a) ∧ T.Rect5 sense (T.trailEnd sense a))) := by
  unfold role Low.kind at h
  split at h
  · contradiction
  next f =>
    refine ⟨⟨ha,e,not_not.mp f⟩,?_⟩
    rw [← left_kind ha e,← right_kind ha e,← left_blank ha,← right_blank ha]
    dsimp only at h
    split at h
    next k =>
      split at h
      next q => exact Or.inr (Or.inr ⟨k,q⟩)
      split at h
      next q => exact Or.inl ⟨k,q⟩
      · contradiction
    split at h
    next k =>
      simp only [Bool.and_eq_true,beq_iff_eq] at k
      exact Or.inr (Or.inl ⟨k.2,k.1⟩)
    · contradiction

end


end Net
end Crown.Frame
