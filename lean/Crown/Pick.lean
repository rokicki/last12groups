import Crown.Way
/-! An independent choice of type D fours and the new labels. -/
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

structure Pick (T : Net F) where
  which : Row -> Prop
  can : ∀ r ∈ T.Z, which r -> T.Can r
  apart : ∀ a, T.ok a -> which (T.home a) -> ¬ which (T.home a.rev)

def single (_ha : T.ok a) (k : T.Can (T.home a)) : Pick T where
  which r := r = T.home a
  can _ _ e := e.symm ▸ k
  apart b hb e g := T.base_ne b (same_origin hb hb.rev (e.trans g.symm))

namespace Pick
variable (S : Pick T)

def onRay (a : Ray) := S.which (T.home a)
def label (a : Ray) :=
  if S.onRay a then mate (T.base a) (T.ink a)
  else if S.onRay a.rev then mate (T.base a.rev) (T.ink a)
  else if S.onRay (T.side a) then mate (T.base (T.side a)) (T.ink a)
  else T.ink a

theorem on_pair (ha : T.ok a) (t : S.onRay a) : T.val a = 4 ∧ T.kind a :=
  (can_iff ha).mp (S.can _ ha.here.1 t)

theorem off_rev (ha : T.ok a) (t : S.onRay a) : ¬ S.onRay a.rev :=
  S.apart _ ha t

theorem on_spin (ha : T.ok a) : S.onRay (T.spin a) ↔ S.onRay a := by
  unfold onRay
  rw [spin_home ha]

theorem off_side (ha : T.ok a) (t : S.onRay a) : ¬ S.onRay (T.side a) :=
  S.off_rev ha.spin ((S.on_spin ha).mpr t)

theorem on_corner (ha : T.ok a) : S.onRay (T.side (T.side a)) ↔ S.onRay a.rev := by
  unfold onRay
  rw [next_vertex ha]

theorem label_side (ha : T.ok a) : S.label (T.side a) = S.label a := by
  simp only [label,side_ink ha,rev_side,on_spin S ha,spin_base ha,on_corner S ha,corner ha]
  by_cases k : S.onRay (T.side a)
  · have t := S.off_rev ha.side k
    have w := S.off_side ha.side k
    rw [rev_side,S.on_spin ha] at t
    rw [S.on_corner ha] at w
    simp [k,t,w]
  · simp [k]

theorem labeled (t : S.onRay a) : S.label a = mate (T.base a) (T.ink a) := by
  rw [label,ite_eq_left t]

theorem labeled_rev (ha : T.ok a) (t : S.onRay a.rev) :
    S.label a = mate (T.base a.rev) (T.ink a) := by
  have k := S.off_rev ha.rev t
  rw [Ray.rev_rev] at k
  rw [label,ite_eq_right k,ite_eq_left t]

theorem labeled_side (ha : T.ok a) (t : S.onRay (T.side a)) :
    S.label a = mate (T.base (T.side a)) (T.ink a) := by
  rw [<-S.label_side ha,S.labeled t,side_ink ha]

theorem keep (p : ¬ S.onRay a) (q : ¬ S.onRay a.rev) (r : ¬ S.onRay (T.side a)) :
    S.label a = T.ink a := by rw [label,ite_eq_right p,ite_eq_right q,ite_eq_right r]

theorem exchange (ha : T.ok a) (t : S.onRay a) :
    S.label a = mate (T.base a.rev) (T.ink a.rev) ∧
    S.label a.rev = mate (T.base a.rev) (T.ink a) := by
  have k := (S.on_pair ha t).2
  unfold kind at k
  rw [S.labeled t,S.labeled_rev ha.rev (by rw [Ray.rev_rev];exact t),Ray.rev_rev,k,
    mate_mate,mate_comm (T.base a),mate_mate]
  exact ⟨rfl,rfl⟩

end Pick
end

end Net
end Crown.Frame
