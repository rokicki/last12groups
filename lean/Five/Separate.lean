import Five.Selection

/-! The selected groups have disjoint vertex sets. -/
namespace Crown.Frame.Sight
open List Col
variable {α : Type} {u v : Nat} {c : Col} {s t : Tone}

open Class12 (roll)


theorem unique_list {α : Type} (s : List α) :
    ∃ l : List α, l.Nodup ∧ ∀ a, a ∈ l ↔ a ∈ s := by
  classical
  induction s with
  | nil => exact ⟨[],by simp,by simp⟩
  | cons a s ih =>
    obtain ⟨l,n,h⟩ := ih
    by_cases k : a ∈ l
    · refine ⟨l,n,fun b => ?_⟩
      rw [mem_cons,← h]
      exact ⟨Or.inr,fun t => t.elim (fun e => e.symm ▸ k) id⟩
    · exact ⟨a::l,nodup_cons.mpr ⟨k,n⟩,by simp [h]⟩

theorem flat_nd {β : Type} {l : List α} {f : α → List β} (nd : l.Nodup)
    (u : ∀ x0 ∈ l, (f x0).Nodup)
    (v : ∀ x0 ∈ l, ∀ y0 ∈ l, ∀ a ∈ f x0, a ∈ f y0 → x0=y0) : (l.flatMap f).Nodup := by
  induction l with
  | nil => simp
  | cons x0 l ih =>
    rw [nodup_cons] at nd
    have m (a) (k : a ∈ l) := mem_cons_of_mem x0 k
    rw [flatMap_cons,nodup_append]
    refine ⟨u _ mem_cons_self,ih nd.2 (fun a h => u _ (m a h))
      (fun a h b k => v _ (m a h) _ (m b k)),?_⟩
    rintro a h b j rfl
    obtain ⟨y0,k,s⟩ := mem_flatMap.mp j
    exact nd.1 ((v x0 mem_cons_self y0 (m y0 k) a h s).symm ▸ k)

end Crown.Frame.Sight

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

variable {H J : Hub} {m : Catalog}

abbrev Reader := Ray × Bool

def team (T : Net F) (H : Hub) : List Reader :=
  (T.rects H).map (fun a => (a,H.dir)) ++
  (T.spans H).map (fun a => (T.brace H.dir a,!H.dir))

def houses (T : Net F) (H : Hub) := (T.team H).map (fun z => T.home z.1)

theorem in_houses (T : Net F) (H : Hub) (r : Row) :
    r ∈ T.houses H ↔ (∃ a ∈ T.rects H, T.home a=r) ∨
      (∃ a ∈ T.spans H, T.home (T.brace H.dir a)=r) := by
  simp only [houses,team,map_append,map_map,Function.comp_apply,mem_append,mem_map]

namespace IsHub
variable (p : T.IsHub H)
include p

theorem rects_nd : (T.rects H).Nodup := by
  have u : H.a ≠ T.second H := fun e => (p.fst.1 |> distinct_base)
    ((congrArg T.home e).trans (lead_home p.fst.1 H.dir))
  have v : H.a ≠ T.thirdAt H := by
    intro e
    have k := (congrArg T.base e).trans p.third_col
    revert k;cases T.base H.a <;> decide
  have w : T.second H ≠ T.thirdAt H := by
    intro e
    have k := p.second_col.symm.trans ((congrArg T.base e).trans p.third_col)
    revert k;cases T.base H.a <;> decide
  unfold rects
  split <;> simp [u,v,w]

theorem spans_nd : (T.spans H).Nodup := by
  unfold spans;split
  · exact p.rects_nd
  · simp

theorem houses_nd (c : listTest m) (k : braceTest m) : (T.houses H).Nodup := by
  simp only [houses,team,map_append,map_map,nodup_append]
  refine ⟨nd_image p.rects_nd (fun a j b h e =>
    ((p.rect j).unique (p.rect h) rigid_brick e).1),nd_image p.spans_nd ?_,?_⟩
  · intro a j b h e
    exact same_brace (p.rect (T.spans_subset H j)) (p.braced c k j)
      (p.rect (T.spans_subset H h)) (p.braced c k h) e
  · intro a j b h
    obtain ⟨x0,u,rfl⟩ := mem_map.mp j
    obtain ⟨y0,v,rfl⟩ := mem_map.mp h
    exact unlike (p.rect u) (p.braced c k v)

theorem houses_in (c : listTest m) (k : braceTest m) : T.houses H ⊆ T.Z := by
  intro r h
  rcases (in_houses _ _ _).mp h with ⟨a,u,rfl⟩|⟨a,v,rfl⟩
  · exact (p.rect u).1.here.1
  · exact (p.braced c k v).1.here.1

theorem common_house (c : listTest m) (k : braceTest m) (q : T.IsHub J)
    (u : r ∈ T.houses H) (v : r ∈ T.houses J) : H=J := by
  rcases (in_houses _ _ _).mp u with ⟨a,x0,rfl⟩|⟨a,x0,rfl⟩ <;>
    rcases (in_houses _ _ _).mp v with ⟨b,y0,e⟩|⟨b,y0,e⟩
  · exact p.common_rect q x0 y0 e.symm
  · exact (unlike (p.rect x0) (q.braced c k y0) e.symm).elim
  · exact (unlike (q.rect y0) (p.braced c k x0) e).elim
  · have j := T.spans_subset H x0
    have l := T.spans_subset J y0
    exact p.common_rect q j l (congrArg T.home
      (same_brace (p.rect j) (p.braced c k x0) (q.rect l) (q.braced c k y0) e.symm))

end IsHub

end


end Net
end Crown.Frame
