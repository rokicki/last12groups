import Five.Pool

/-! Completeness of the proposed singletons and groups, before
the addition of degree flags. -/
namespace Crown.Frame
open List Col
open Class12 (D Row Rows Paint par par_perm Integral Exact roll roll_perm
  Motion Rotates Rotations on_set injective_on map_extends nodup_cons_parts
  row_sub allperm par_point par_map par_xor par_agree)
variable {r s : Row}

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


theorem first_labels (T : Net five) (C : Registry) (e : H.full=false) :
    T.labelsOf C (T.team H) =
      [T.labelAt C (H.a,H.dir),T.labelAt C (T.second H,H.dir),
       T.labelAt C (T.brace H.dir H.a,!H.dir)] := by
  simp [labelsOf,team,rects,spans,e]

theorem triple_labels (T : Net five) (C : Registry) (e : H.full=true) :
    T.labelsOf C (T.team H) =
      [T.labelAt C (H.a,H.dir),T.labelAt C (T.second H,H.dir),
       T.labelAt C (T.thirdAt H,H.dir),T.labelAt C (T.brace H.dir H.a,!H.dir),
       T.labelAt C (T.brace H.dir (T.second H),!H.dir),
       T.labelAt C (T.brace H.dir (T.thirdAt H),!H.dir)] := by
  simp [labelsOf,team,rects,spans,e]

theorem grouped (t : T.Ready C) (p : T.IsHub H) : T.labelsOf C (T.team H) ∈ C.groups := by
  rw [Registry.groups,mem_filter,rings_labels (fun _ h => t.team p h)]
  refine ⟨?_,congrArg Bool.not (p.allowed t.list t.brace)⟩
  cases e : H.full
  · rw [first_labels T C e]
    exact mem_append_left _ (Registry.short_mem (t.in_pool p.fst (p.at_first e))
      (t.in_pool p.snd (p.at_second e)) (t.attach p.fst p.snd rfl))
  · rw [triple_labels T C e]
    have a := t.in_pool p.fst (p.at_three e (by simp [rects,e]))
    have b := t.in_pool p.snd (p.at_three e (by simp [rects,e]))
    have c := t.in_pool (p.more e) (p.at_three e (by simp [rects,e]))
    exact mem_append_right _ (Registry.large_mem a b c (t.attach p.fst p.snd rfl)
      (t.attach p.snd (p.more e) (lead_lead p.fst.1 _))
      (t.attach (p.more e) p.fst (lead_trail p.fst.1 _)))

def Batch (T : Net five) (C : Registry) (l : List Reader) :=
  (∃ v, l=[v] ∧ T.Listed C v ∧ T.role v.2 v.1=0) ∨
    ∃ H, T.IsHub H ∧ l=T.team H

theorem Batch.listed (p : T.Batch C l) (t : T.Ready C) (e : v ∈ l) : T.Listed C v := by
  rcases p with ⟨r,rfl,p,_⟩|⟨H,q,rfl⟩
  · rw [mem_singleton.mp e];exact p
  · exact t.team q e

theorem Batch.mem (p : T.Batch C l) (t : T.Ready C) : T.labelsOf C l ∈ C.allLow := by
  rcases p with ⟨v,rfl,h,e⟩|⟨H,q,rfl⟩
  · exact mem_append_left _ (mem_map_of_mem (h.in_pool e))
  · exact mem_append_right _ (grouped t q)

theorem Batch.lens (p : T.Batch C l) :
    l.length=1 ∨ l.length=3 ∨ l.length=6 := by
  rcases p with ⟨v,rfl,_,_⟩|⟨H,q,rfl⟩
  · exact Or.inl rfl
  · rw [team_size];split <;> simp

theorem Batch.adjoin (p : T.Batch C l) (t : T.Ready C) (h : l.length ≠ 1)
    (u : j<l.length) {dir : Bool} {g : Rose}
    (e : T.Admits (T.base (T.positioned (peek l j) k).rev) dir
      (T.positioned (peek l j) k).rev g) :
    cannotMeet (C.rings (T.labelsOf C l)) j k g = false := by
  rw [rings_labels (fun _ h => p.listed t h)]
  rcases p with ⟨v,rfl,_,_⟩|⟨H,q,rfl⟩
  · exact (h rfl).elim
  · exact q.may_meet t.list t.brace u e

end


end Net
end Crown.Frame
