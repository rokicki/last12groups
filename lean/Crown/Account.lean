import Crown.Loss
/-! The loss estimate allows repeated rim vertices. -/
namespace Crown.Frame
open List Col
open Class12 (D Row Rows Paint par par_perm Integral Exact roll roll_perm
  Motion Rotates Rotations on_set injective_on map_extends nodup_cons_parts
  row_sub allperm par_point par_map par_xor par_agree)
variable {d : Job} {F : Frame d} {u : F.Names} {P Q : Rows} {r s : Row} {n : Int}

namespace Net
variable {T : Net F} {i j : D}
variable {a b c : Ray}

noncomputable section
open Classical

open Tile Loop
variable {L M : List Bay} {m n₀ k i₀ j₀ : Nat} {K : List Stamp}

variable {U V : Sketch} {I : List Ray}

variable {J : List Nat} {X : Rows}

theorem heap_four (h : 0 < T.heap.count r) : 4 ≤ T.heap.count r := by
  have k := count_pos_iff.mp h
  rw [heap,mem_map] at k
  obtain ⟨a,p,rfl⟩ := k
  have ha := in_rays.mp p
  rw [heap_count ha.here.1]
  exact ha.size

theorem boundary_loss (s : T.Shows U L I) (j : L.length=J.length)
    (w : T.heap.Perm ((L.flatMap T.visits ++ I.flatMap T.filled) ++ X)) :
    low T.heap 4 ≤ low (pile J (T.names L) ++ X) 4 + points U.core + losses U.rim J := by
  have g : (T.oldPoints I ++ T.penalties L J).length = points U.core + losses U.rim J := by
    rw [length_append,pen_len,old_length,s.core,s.rim]
  rw [Nat.add_assoc,<-g]
  apply pay_loss
  intro r
  have h := w.count_eq r
  simp only [count_append] at h
  rw [count_append,count_append]
  by_cases p : T.heap.count r = 4
  · have e := s.inside
    by_cases q : r ∈ I.flatMap T.filled
    · have := old_covers e p q
      unfold credit
      split <;> split <;> omega
    · rw [count_eq_zero.mpr q] at h
      have u := pen_count s.sound j p
      unfold credit
      split <;> split <;> omega
  · have z : T.heap.count r=0 ∨ 4<T.heap.count r := by
      by_cases k : 0<T.heap.count r
      · have := heap_four k; omega
      · omega
    unfold credit
    split <;> split <;> omega

theorem names_in (h : T.Sound L) {r : Row} (m : r ∈ T.names L) : r ∈ T.heap := by
  obtain ⟨x,u,rfl⟩ := mem_map.mp m
  exact mem_map_of_mem (in_rays.mpr (h _ u).1)

theorem count_gain {N : List Nat} (s : T.Shows U L I) (j : L.length=J.length)
    (w : T.heap.Perm ((L.flatMap T.visits ++ I.flatMap T.filled) ++ X))
    (q : N.length=Q.length) (nd : Q.Nodup) (p : ∀ r ∈ Q, r ∉ T.heap)
    (t : points U.core + losses U.rim J < points N) :
    Ahead T.heap ((pile J (T.names L) ++ pile N Q) ++ X) := by
  have h : ∀ r ∈ Q, r ∉ pile J (T.names L) ++ X := by
    intro r m l
    apply p r m
    rcases mem_append.mp l with a|a
    · exact names_in s.sound (pile_sub a)
    · exact w.symm.subset (mem_append_right _ a)
  have y := new_points q nd h
  have g := boundary_loss s j w
  left
  rw [low_perm (perm_append_comm.append_right X),append_assoc]
  omega
end


end Net
end Crown.Frame
