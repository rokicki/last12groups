import Five.TriangleCost

/-! Every apex is the corner opposite exactly one edge, whether or
not that edge is selected. The spare apex prices are nonnegative. -/
namespace Crown.Frame
open List Col
open Class12 (D Row Rows Paint par par_perm Integral Exact roll roll_perm
  Motion Rotates Rotations on_set injective_on map_extends nodup_cons_parts
  row_sub allperm par_point par_map par_xor par_agree)

namespace Net
variable {T : Net five} {i j : D}
variable {a b c : Ray}

noncomputable section
open Classical

open Sight
variable {i0 : Col}
variable {sense : Bool} {axis : Col}

variable {k : Nat} {w : List Nat}

variable {i : Col} {h : Bool} {B : Bans}

variable {C : Registry} {H : Hub} {v u0 : Reader} {l : List Reader} {j : Nat}
variable {A : Layout T C} {p u : Pin} {o : Parcel}


variable {S : Stock} {P : Fees} {f : Bool} {x : Clip}

theorem both_ends {w : Ray → Int}
    (h : ∀ a, T.ok a → a.2=true → 0 ≤ w a + w a.rev) : 0 ≤ T.total w := by
  have b : 0 ≤ T.total (fun a => w a + w a.rev) := by
    apply total_pos
    intro a ha
    cases e : a.2
    · have v := h a.rev ha.rev (by simp [e])
      rw [Ray.rev_rev,Int.add_comm] at v;exact v
    · exact h a ha e
  rw [total_add,total_rev] at b;omega

theorem tip_nonneg (T : Net five) (P : Fees) (C : Registry) (a : Ray) :
    0 ≤ T.tipCost C P a := by
  unfold tipCost
  split
  · exact P.tip_pos _
  · exact Int.le_refl _

theorem Covers.angle_sum (s : Covers A S) (t : T.Ready C) (q : angleTest C P S) :
    0 ≤ T.total (T.angleCost C P) ∧
    0 ≤ T.total (T.bandCost C P) + T.total (T.tipCost C P) := by
  obtain ⟨f,g⟩ := Bool.and_eq_true_iff.mp q
  refine ⟨face_pos (fun _ ha => s.triangle t f ha),?_⟩
  rw [← T.total_side (T.tipCost C P),← total_add]
  apply both_ends
  intro a ha e
  by_cases u : T.number C.D a ∈ P.focus
  · have := s.band t g ha e u;omega
  have m := T.tip_nonneg P C (T.side a)
  have n := T.tip_nonneg P C (T.side a.rev)
  simp only [bandCost,Fees.triple,Fees.bandFee,Fees.marked,Std.HashSet.contains_iff_mem,
    ticket_abs,number_rev,u,↓reduceIte]
  omega
end


end Net
end Crown.Frame
