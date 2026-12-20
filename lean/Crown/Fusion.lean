import Crown.Light
/-! Counting the two new sectors and the united pair of ends. -/
namespace Crown.Frame
open List Col
open Class12 (D Row Rows Paint par par_perm Integral Exact roll roll_perm
  Motion Rotates Rotations on_set injective_on map_extends nodup_cons_parts
  row_sub allperm par_point par_map par_xor par_agree)
variable {d : Job} {F : Frame d} {u : F.Names} {P Q : Rows} {r s : Row} {n : Int}

theorem pieces {α : Type} {r A : List α} (nd : r.Nodup) (sub : r ⊆ A) :
    ∃ s, A.Perm (r ++ s) := by
  induction r generalizing A with
  | nil => exact ⟨A,.refl _⟩
  | cons e r ih =>
    rw [nodup_cons] at nd
    obtain ⟨l,t,rfl⟩ := mem_iff_append.mp (sub (a:=e) mem_cons_self)
    have h : r ⊆ l ++ t := by
      intro x j
      have q : x ∈ e :: (l++t) := perm_middle.subset (sub (mem_cons_of_mem _ j))
      exact (mem_cons.mp q).resolve_left (fun eq => nd.1 (eq ▸ j))
    obtain ⟨s,hs⟩ := ih nd.2 h
    exact ⟨s,perm_middle.trans (hs.cons e)⟩

def unite (r s t : Row) := if t=s then r else t

theorem combined (k : r ≠ s) (P : Rows) :
    (P.map (unite r s)).count r = P.count r + P.count s := by
  induction P with
  | nil => rfl
  | cons t P ih =>
    rw [map_cons,count_cons,count_cons,count_cons,ih]
    by_cases h : t=s
    · subst t; simp [unite,Ne.symm k,Nat.add_assoc]
    · simp [unite,h];omega

theorem unused_name (k : r ≠ s) (P : Rows) : (P.map (unite r s)).count s = 0 := by
  rw [count_eq_zero]
  intro m
  obtain ⟨t,_,e⟩ := mem_map.mp m
  unfold unite at e
  split at e
  · contradiction
  · contradiction

theorem retained {t : Row} (e : t ≠ r) (k : t ≠ s) (P : Rows) :
    (P.map (unite r s)).count t = P.count t := by
  rw [count_eq_countP,count_eq_countP,countP_map]
  apply countP_congr
  intro w _
  simp only [Function.comp_apply,beq_iff_eq,unite]
  split
  next eq => simp [eq,Ne.symm e,Ne.symm k]
  rfl

theorem absent {α : Type} [BEq α] [LawfulBEq α] {a b : α} (e : a ≠ b) (k : Nat) :
    (replicate k b).count a = 0 := by
  rw [count_eq_zero]
  simp [e,mem_replicate]

namespace Net
open Loop

namespace Sector
variable {T : Net F} {a b c : Ray} {L : Loop} (g : T.Sector a b L)
include g
theorem partition :
    ∃ P : Rows, T.heap.Perm (replicate (a::L).length (T.home a) ++ P) ∧
      (splitNames T a b L).Perm (replicate (a::L).length [] ++
        P.map (unite (T.home a.rev) (T.home b.rev))) := by
  obtain ⟨M,h⟩ := pieces g.nd (A:=T.rays) (fun _ m => in_rays.mpr (g.inside _ m).1)
  have t := (nodup_append.mp (h.nodup_iff.mp T.rays_nd)).2.2
  refine ⟨M.map T.home,?_,?_⟩
  · refine (h.map T.home).trans ?_
    rw [map_append,map_inj_left.mpr (show ∀ i ∈ a::L, T.home i = T.home a from
      fun _ m => (g.inside _ m).2),map_const']
  · refine (h.map (name T a b L)).trans ?_
    have z : ∀ i ∈ a::L, name T a b L i = [] := fun i k => ite_eq_left k
    rw [map_append,map_inj_left.mpr z,map_const',map_map]
    apply Perm.append_left
    apply Perm.of_eq
    apply map_inj_left.mpr
    intro i k
    exact ite_eq_right (fun e => t i e i k rfl)
end Sector

end Net
end Crown.Frame
