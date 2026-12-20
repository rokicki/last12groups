import Five.CutRule

/-! Apply the sector inequalities to every reading obtained by
simultaneous changes at fours. -/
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

theorem compare {u₁ x₁ y₁ : Nat} (g : fine u₁ k x₁ y₁) : compareCut u₁ k x₁ y₁ :=
  decide_eq_true (show ¬ (0 < dif u₁ k x₁ y₁ 4 ∨ dif u₁ k x₁ y₁ 4 = 0 ∧
    (0 < dif u₁ k x₁ y₁ 6 ∨ dif u₁ k x₁ y₁ 6 = 0 ∧ 0 < dif u₁ k x₁ y₁ 8)) from g)

theorem split_test (t : T.Best) (ha : T.ok a) (g : T.known a w) (k : Nat) :
    checkCut (T.base a) w (T.clues a) k := by
  unfold checkCut
  dsimp only
  rw [clues_len]
  split
  next e =>
    obtain ⟨c,l,d,y⟩ := e
    rw [clues_take ha (by omega)] at y
    obtain _|k := k
    · omega
    have b : k+1 < T.val a := by omega
    have u : ∃ n, k+1 = 2*n := ⟨(k+1)/2,by omega⟩
    have s := proper ha b u y
    obtain ⟨x,r,h,p⟩ := s.restrictions t
    rw [length_cons,walk_length] at h p
    have hx := even_val ha
    have hy := even_val ha.rev
    have hz := even_val (ha.adv (k+1)).rev
    have f := exact_cut hx (show even4 (k+1) from ⟨c,d⟩)
      (by unfold even4 at hx ⊢;omega) hy hz p
    have cut := truncate_cut hy.1 hz.1 f
    rw [clues_first ha,clues_at ha b]
    simp only [clue,Bool.and_eq_true,Bool.not_eq_true',beq_eq_false_iff_ne]
    refine ⟨⟨⟨x,r⟩,?_⟩,any_eq_true.mpr ⟨_,use_degree ha.rev (g 0 (by omega)),
      any_eq_true.mpr ⟨_,use_degree (ha.adv _).rev (g _ b),compare cut⟩⟩⟩
    by_cases m : k+1 = 4
    · have z : ((T.clues a).take (k+1)).tail =
          (walk T.spin (T.spin a) k).map T.clue := by
        rw [clues,ring,← map_take,take_walk _ _ (Nat.le_of_lt b),walk];rfl
      rw [z]
      refine (Bool.or_eq_true _ _).mpr (Or.inr (all_eq_true.mpr ?_))
      intro u hu
      obtain ⟨v,hv,rfl⟩ := mem_map.mp hu
      simp [clue,h m v hv]
    · simp [show k ≠ 3 by omega]
  · rfl

theorem permitted (t : T.Best) (ha : T.ok a) (g : T.known a w) :
    Sight.allowed (T.base a) a.2 (T.star a) w := by
  rw [Sight.allowed]
  refine (Bool.and_eq_true _ _).mpr ⟨?_,all_eq_true.mpr ?_⟩
  · simp only [Bool.not_eq_true',isEmpty_eq_false_iff]
    exact ne_nil_of_mem (clue_mem ha)
  · intro p hp
    obtain ⟨S,rfl⟩ := every_reading ha hp
    exact all_eq_true.mpr fun k _ => split_test (T:=S.recolor) t ha g k

end


end Net
end Crown.Frame
