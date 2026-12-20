import Crown.Links
/-! A four occurs at most once along the boundary of two stars. -/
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

def names (T : Net F) (L : List Bay) := L.map (fun x => T.home x.1)

theorem off_iff : T.off a L ↔ T.home a ∉ T.names L := by
  unfold names off
  rw [mem_map]
  exact ⟨fun h ⟨q,m,k⟩ => h q m k,fun h x m k => h ⟨x,m,k⟩⟩

theorem one_strip (ha : T.ok a) (r : Row) (h : i₀+m ≤ T.val a) :
    (T.names (T.strip a i₀ m)).count r ≤ 1 := by
  induction m generalizing i₀ with
  | zero => simp [strip_nil,names]
  | succ m ih =>
    rw [strip_cons,names,map_cons,count_cons]
    by_cases e : T.home (T.tip a i₀) = r
    · change (T.names _).count r + _ ≤ _
      have t := strip_off (i₀:=i₀+1) (m:=m) ha i₀ (by omega) (by omega) (by omega)
      rw [off_iff,e] at t
      rw [count_eq_zero.mpr t];split <;> decide
    · simp only [beq_iff_eq,e,↓reduceIte,Nat.add_zero]
      exact ih (by omega)

theorem same_strip (T : Net F) (a : Ray) :
    T.names (T.acrossRim a) = T.names (T.strip a 1 (T.val a-3+1)) := by
  rw [strip_cons,acrossRim];rfl

theorem from_half (ha : T.ok a) (g : r ∈ T.names (T.acrossRim a)) :
    T.Near r (T.home a) ∧ r ≠ T.home a ∧ r ≠ T.home a.rev ∧ r ≠ T.home (T.cap a) := by
  have z := ha.size
  rw [same_strip,names,mem_map] at g
  obtain ⟨x,v,rfl⟩ := g
  obtain ⟨j,h,l,rfl⟩ := strip_in.mp v
  change T.Near (T.home (T.tip a j)) _ ∧ T.home (T.tip a j) ≠ _ ∧ T.home (T.tip a j) ≠ _
    ∧ T.home (T.tip a j) ≠ _
  refine ⟨Or.inr ⟨(T.ray a j).rev,(ha.adv j).rev,(tip_home ha j).symm,
    by rw [Ray.rev_rev,ha.loc]⟩,tip_distinct ha j,?_,?_⟩
  · intro e
    have t := tip_inj ha (by omega : j<T.val a) (by omega : 0<T.val a)
      (e.trans (tip_home ha 0).symm)
    omega
  · rw [<-tip_last ha (by omega : T.val a-1+1=T.val a)]
    intro e
    have t := tip_inj ha (by omega : j<T.val a) (by omega : T.val a-1<T.val a) e
    omega

theorem half_apart (ha : T.ok a) (d4 : deg r=4) (p : r ∈ T.names (T.acrossRim a))
    (q : r ∈ T.names (T.acrossRim a.rev)) : False := by
  obtain ⟨h,u,v,w⟩ := from_half ha p
  obtain ⟨g,_,_,y⟩ := from_half ha.rev q
  rw [cap,Ray.rev_rev] at y
  rcases common_near ha d4 h g with h|h
  · exact h.elim u (fun h => h.elim y v)
  · rw [Touch,Ray.rev_rev] at h
    exact h.elim v (fun h => h.elim w u)

theorem one_mark (ha : T.ok a) (d4 : deg r=4) :
    (T.names (T.acrossRim a ++ T.acrossRim a.rev)).count r ≤ 1 := by
  have bound {b : Ray} (hb : T.ok b) : (T.names (T.acrossRim b)).count r ≤ 1 := by
    have := hb.size
    rw [same_strip]
    exact one_strip hb r (by omega)
  rw [names,map_append,count_append]
  change (T.names (T.acrossRim a)).count r + (T.names (T.acrossRim a.rev)).count r ≤ 1
  by_cases e : r ∈ T.names (T.acrossRim a)
  · rw [count_eq_zero.mpr (half_apart ha d4 e),Nat.add_zero]; exact bound ha
  · rw [count_eq_zero.mpr e,Nat.zero_add];exact bound ha.rev
end


end Net
end Crown.Frame
