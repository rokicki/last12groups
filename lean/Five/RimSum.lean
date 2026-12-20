import Five.Missing

/-! Distinct demands use distinct rim payments. The remaining
payments are all nonnegative. -/
namespace Crown.Frame.Sight
open List Col
variable {α : Type} {u v : Nat} {c : Col} {s t : Tone}

open Class12 (roll)


variable {β γ : Type} {l : List α}

theorem pull_nd {f : α → β} (h : (l.map f).Nodup) : l.Nodup := by
  rw [Nodup,pairwise_map] at h
  exact h.imp (fun e y => e (congrArg f y))

theorem flat_select {f g : α → List β} (nd : (l.flatMap g).Nodup)
    (h : ∀ a ∈ l, (f a).Nodup ∧ f a ⊆ g a) : (l.flatMap f).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [flatMap_cons,nodup_append] at nd ⊢
    rw [forall_mem_cons] at h
    refine ⟨h.1.1,ih nd.2.1 h.2,?_⟩
    intro b p c r
    obtain ⟨k,w,y⟩ := mem_flatMap.mp r
    exact nd.2.2 _ (h.1.2 p) _ (over_cases w ((h.2 k w).2 y))

theorem subtotal {q : List α} (f : α → Int) (h : ∀ a, 0 ≤ f a)
    (nd : l.Nodup) (u : l ⊆ q) : (l.map f).sum ≤ (q.map f).sum := by
  induction l generalizing q with
  | nil =>
    simp only [map_nil,sum_nil]
    induction q with
    | nil => exact Int.le_refl _
    | cons a q ih =>
      rw [map_cons,sum_cons]
      exact Int.add_nonneg (h _) (ih (nil_subset _))
  | cons a l ih =>
    obtain ⟨t,p⟩ := pluck (u mem_cons_self)
    rw [sum_eq (p.map f),map_cons,map_cons,sum_cons,sum_cons]
    apply Int.add_le_add (Int.le_refl _)
    obtain ⟨k,r⟩ := nodup_cons.mp nd
    apply ih r
    intro b m
    exact (mem_cons.mp (p.subset (u (mem_cons_of_mem _ m)))).resolve_left (by rintro rfl;exact k m)

end Crown.Frame.Sight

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

variable {z : Demand} {x₀ y₀ : Ray}

def sourceClip (z : Demand) : Clip := (.low z.1,z.2.1)

theorem Layout.debit_nd (A : Layout T C) (t : T.Ready C) : A.debits.Nodup := by
  apply pull_nd (f:=sourceClip)
  rw [Layout.debits,map_flatMap]
  have k : A.clips.Nodup := pull_nd ((A.all t).nodup_iff.mpr T.rays_nd)
  refine flat_select k ?_
  intro o m
  cases o with
  | high => simp [Parcel.debits]
  | low l =>
    have q : T.Batch C l := A.valid _ m
    simp only [Parcel.debits,map_map,Function.comp_def,sourceClip]
    constructor
    · have h := nd_image (f:=Prod.mk (Parcel.low l)) q.rim_nd
        (fun _ _ _ _ e => (Prod.mk.inj e).2)
      rw [map_map] at h;exact h
    intro x h
    obtain ⟨s,e,rfl⟩ := mem_map.mp h
    exact mem_map_of_mem (pos_iff.mpr ((q.geometry t).2 s e).1)

theorem Layout.receivers (A : Layout T C) (t : T.Ready C) : (A.debits.map T.receive).Nodup :=
  nd_image (A.debit_nd t) fun _ u _ v eq =>
    (owes_iff.mp u).unique t (owes_iff.mp v) eq

theorem Covers.rim_sum (s : Covers A S) (t : T.Ready C) (q : rimTest C P S) :
    (A.debits.map (T.requested C P)).sum ≤ T.total (A.deposit P) := by
  have u : A.debits.map T.receive ⊆ T.rays := by
    intro a h
    obtain ⟨z,e,rfl⟩ := mem_map.mp h
    exact in_rays.mpr ((owes_iff.mp e).ok t)
  have y := Sight.subtotal _ (A.deposit_pos P) (A.receivers t) u
  rw [map_map] at y
  exact Int.le_trans (sum_less (fun _ e => s.reimbursed t q (owes_iff.mp e))) y

end


end Net
end Crown.Frame
