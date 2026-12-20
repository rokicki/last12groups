import Crown.Pick

/-! Only the frame on each spoke changes. The two adjacent triangles
determine the same new value since the signed difference at the far
end of the spoke has been preserved. -/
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

namespace Pick
variable (S : Pick T)

def adjust (a : Ray) :=
  F.go (T.center a) (T.base a)
    (way d a.2 (T.base a) (T.ink a) - way d a.2 (T.base a) (S.label a))

def value (a : Ray) :=
  if S.onRay a then S.adjust a.rev
  else if S.onRay a.rev then S.adjust a
  else T.center a

theorem value_rev (ha : T.ok a) : S.value a.rev = S.value a := by
  have k : T.center a.rev = T.center a := rfl
  unfold value
  rw [Ray.rev_rev,k]
  by_cases e : S.onRay a
  · simp [e,S.off_rev ha e]
  · simp [e]

theorem unchanged (p : ¬ S.onRay a) (q : ¬ S.onRay a.rev) :
    S.value a = T.center a := by simp [value,p,q]

theorem enters (ha : T.ok a) (t : S.onRay a.rev) :
    S.value a = S.adjust a := by
  have g := S.off_rev ha.rev t
  rw [Ray.rev_rev] at g
  simp [value,g,t]

theorem from_spoke (ha : T.ok a) (t : S.onRay a.rev) :
    T.Aligned S.label S.value a := by
  have q := S.off_rev ha.rev t
  rw [Ray.rev_rev] at q
  have l := S.off_rev ha.side.side ((S.on_corner ha).mpr t)
  rw [rev_side,S.on_spin ha.side] at l
  rw [Aligned,S.enters ha t,S.unchanged l (by rw [rev_side,S.on_spin ha];exact q),adjust,
    F.add,Int.sub_add_cancel]
  exact true_step ha

theorem to_spoke (ha : T.ok a) (t : S.onRay (T.side a)) :
    T.Aligned S.label S.value a := by
  have p := S.off_rev ha.side t
  have q := S.off_side ha.side t
  rw [rev_side,S.on_spin ha] at p
  rw [S.on_corner ha] at q
  obtain ⟨m,n⟩ := S.exchange ha.side t
  rw [S.label_side ha,rev_side,spin_base ha] at m
  rw [rev_side,side_ink ha,spin_base ha] at n
  rw [Aligned,S.unchanged p q,value,ite_eq_left t,rev_side,adjust,spin_snd,
    spin_base ha,way_neg,way_neg,n,show ∀ x y : Int, -x - -y = y-x by intros;omega,way_diff]
  have e := true_step ha
  unfold Aligned at e
  rw [m,show T.center (T.spin a) = T.center (T.side a) from rfl,<-e,go_switch]

theorem outside (ha : T.ok a) (p : ¬ S.onRay a) : T.Aligned S.label S.value a := by
  by_cases q : S.onRay a.rev
  · exact S.from_spoke ha q
  by_cases u : S.onRay (T.side a)
  · exact S.to_spoke ha u
  rw [Aligned,S.unchanged p q,S.unchanged u (by rw [rev_side,S.on_spin ha];exact p),
    S.keep p q u]
  exact true_step ha

theorem after (ha : T.ok a) : T.Aligned S.label S.value a := by
  by_cases p : S.onRay a
  · exact third_step (fun _ => S.label_side) ha
      (S.outside ha.side (S.off_side ha p))
      (S.outside ha.side.side (mt (S.on_corner ha).mp (S.off_rev ha p)))
  · exact S.outside ha p

end Pick
end

end Net
end Crown.Frame
