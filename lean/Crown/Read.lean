import Crown.Pairing
/-! The tests on a cyclic reading suffice for a single simultaneous choice. -/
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

def Read (T : Net F) (r : Row) (f : Ray -> Ink) : Prop :=
  ∀ a, T.ok a -> T.home a=r ->
    (T.offer a).has (f a) ∧
    (deg r=4 -> T.offer (T.spin a)=twin (f (T.spin a)) (mate (T.base (T.spin a).rev) (f a))) ∧
    (T.val (T.spin a).rev=4 -> T.offer (T.spin a)=twin (f (T.spin a)) (mate (T.base a) (f a)))

namespace Read
variable {f : Ray -> Ink} (h : T.Read r f)
include h

theorem same (ha : T.ok a) (hb : T.ok b) (u : T.home a = r) (v : T.home b = r)
    (e : deg r=4) : f a ≠ T.ink a ↔ f b ≠ T.ink b := by
  obtain ⟨i,lt,rfl⟩ := relative ha hb (v.trans u.symm)
  clear hb lt v
  induction i with
  | zero => rfl
  | succ i ih =>
    have g := ha.adv i
    have k := (ha.loc i).trans u
    exact ih.trans (twin_synced (((h _ g k).2.1 e).symm.trans
      (offer_before g ((congrArg deg k).trans e)))).symm

theorem sense (ha : T.ok a) (u : T.home a = r) (p : T.Touch a s)
    (e : deg s=4) (k : s ≠ r) :
    ∃ b, T.ok b ∧ T.home b = r ∧ T.home b.rev=s ∧
      (f a ≠ T.ink a ↔ f b ≠ T.ink b) := by
  rcases p with p|rfl|rfl
  · exact (k (p.trans u)).elim
  · exact ⟨T.spin a,ha.spin,(spin_home ha).trans u,rfl,
      (twin_synced (((h _ ha u).2.2 e).symm.trans (offer_after ha e))).symm⟩
  · exact ⟨a,ha,u,rfl,Iff.rfl⟩

theorem consistent (ha : T.ok a) (hb : T.ok b) (u : T.home a = r) (v : T.home b = r)
    (p : T.Touch a s) (q : T.Touch b s) (e : deg s=4) :
    f a ≠ T.ink a ↔ f b ≠ T.ink b := by
  by_cases k : s=r
  · exact h.same ha hb u v (k ▸ e)
  obtain ⟨c,hc,g,j,t⟩ := h.sense ha u p e k
  obtain ⟨d,hd,l,m,n⟩ := h.sense hb v q e k
  have y := determined hc hd (g.trans l.symm) (j.trans m.symm)
  rw [y] at t
  exact t.trans n.symm

theorem realize : ∃ S : Pick T, ∀ a, T.ok a -> T.home a=r -> S.label a=f a := by
  let ch := fun s => deg s=4 ∧ ∃ b, T.ok b ∧ T.home b=r ∧ T.Touch b s ∧ f b ≠ T.ink b
  have k : ∀ s ∈ T.Z, ch s -> T.Can s := by
    rintro s _ ⟨v,b,hb,g,q,n⟩
    exact ((two_modes hb q v ((see hb).mp (h _ hb g).1)).resolve_left n).1
  let S := independent T ch k
  refine ⟨S,fun a ha u => ?_⟩
  have t := (see ha).mp (h _ ha u).1
  by_cases y : f a = T.ink a
  · rw [y]
    apply Classical.byContradiction
    intro l
    obtain ⟨s,p,j⟩ := S.force ha l
    obtain ⟨e,b,hb,v,q,m⟩ := (show ch s from j)
    exact ((h.consistent ha hb u v p q e).mpr m) y
  · obtain ⟨V,z⟩ := t
    obtain ⟨s,p,j⟩ := V.force ha (by rw [z];exact y)
    have e := (V.can _ (p.mem ha) j).1
    have w : S.which s := ⟨e,a,ha,u,p,y⟩
    rw [S.at_vertex ha p w,<-V.at_vertex ha p j,z]
end Read
end


end Net
end Crown.Frame
