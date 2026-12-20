import Crown.Count
/-! Every signed label count is invariant. At a changed face the
contribution can be charged to its unique selected corner. -/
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

variable (f : Bool -> Ink -> Int)

def term (a : Ray) := if S.onRay a then f a.2 (T.ink a) else 0

def changeAt (a : Ray) := S.term f (T.spin (T.spin a)) - S.term f a

theorem no_change (ha : T.ok a) (p : ¬ S.onRay a) :
    S.changeAt f a = 0 := by
  simp [changeAt,term,S.on_spin ha.spin,S.on_spin ha,p]

theorem changes (ha : T.ok a) (p : S.onRay a) :
    S.changeAt f a = f a.2 (S.label a) - f a.2 (T.ink a) := by
  simp [changeAt,term,S.on_spin ha.spin,S.on_spin ha,p,
    opposite ha (S.on_pair ha p).1,S.labeled p]

theorem changes_here (ha : T.ok a) :
    f a.2 (S.label a) - f a.2 (T.ink a) =
      S.changeAt f a + S.changeAt f (T.side a) + S.changeAt f (T.side (T.side a)) := by
  have m := S.on_corner ha
  by_cases p : S.onRay a
  · rw [S.changes f ha p,S.no_change f ha.side (S.off_side ha p),
      S.no_change f ha.side.side (mt m.mp (S.off_rev ha p)),Int.add_zero,Int.add_zero]
  rw [S.no_change f ha p,Int.zero_add]
  by_cases u : S.onRay (T.side a)
  · rw [S.changes f ha.side u,S.no_change f ha.side.side (S.off_side ha.side u),
      S.label_side ha,side_ink ha,side_snd,Int.add_zero]
  rw [S.no_change f ha.side u,Int.zero_add]
  by_cases q : S.onRay a.rev
  · rw [S.changes f ha.side.side (m.mpr q),S.label_side ha.side,S.label_side ha,
      side_ink ha.side,side_ink ha,side_snd,side_snd]
  rw [S.no_change f ha.side.side (mt m.mp q),S.keep p q u,Int.sub_self]

theorem unchanged_cost :
    T.total (fun a => f a.2 (S.label a)) = T.total (fun a => f a.2 (T.ink a)) := by
  have e := total_eq (fun a ha => S.changes_here f (a:=a) ha)
  rw [total_sub,total_add,total_add,T.total_side (S.changeAt f),T.total_side2 (S.changeAt f)] at e
  have z : T.total (S.changeAt f) = 0 := by
    unfold changeAt
    rw [total_sub,T.total_twice (S.term f),Int.sub_self]
  rw [z] at e
  omega

end Pick
end

end Net
end Crown.Frame
