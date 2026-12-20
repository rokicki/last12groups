import Crown.Across
/-! A shared compatibility test for the expense calculations.
If both neighbors are high we impose no extra condition here. -/
namespace Crown.Frame
open List Col
open Class12 (D Row Rows Paint par par_perm Integral Exact roll roll_perm
  Motion Rotates Rotations on_set injective_on map_extends nodup_cons_parts
  row_sub allperm par_point par_map par_xor par_agree)
variable {d : Job} {F : Frame d} {u : F.Names} {P Q : Rows} {r s : Row} {n : Int}

open Net (hit)
def exterior (u v : Star) : Tone :=
  if u.isEmpty then Star.rightOut v else Star.leftOut u

def compatible (i : Col) (h : Bool) (s : Int) (x p y : Tone) (u v : Star) : Bool :=
  if u.isEmpty && v.isEmpty then true else
  let q := exterior u v
  let t := hit u.length 6 + hit v.length 6
  (u.length == 4 || v.length == 4 || apart p q) &&
  triangleTest i h p q y x (s + t) &&
  (u.isEmpty || v.isEmpty ||
    (Star.leftOut u == Star.rightOut v && Star.leftBit u == Star.rightBit v &&
      triangleTest i (!h) q p (Star.leftFar u) (Star.rightFar v) t))

end Crown.Frame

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

theorem thin_four (ha : T.ok a) : ((T.thin a).length==4)=(T.val a==4) := by
  rw [thin_len ha];split
  · rfl
  next h => simp [show T.val a ≠ 4 by omega]

theorem thin_six (ha : T.ok a) : hit (T.thin a).length 6 = hit (T.val a) 6 := by
  rw [thin_len ha];split
  · rfl
  next h => simp [hit,show T.val a ≠ 6 by omega]

theorem thin_eq (h : ¬(T.thin a).isEmpty) : T.thin a=T.star a := by
  unfold thin at *;split
  · rfl
  next g => exact (h (by rw [ite_eq_right g];rfl)).elim

namespace Triple
variable (g : T.Triple a b c)
include g

theorem known_outer (e : ¬((T.thin a.rev).isEmpty && (T.thin c).isEmpty)) :
    exterior (T.thin a.rev) (T.thin c) = T.offer b.rev := by
  unfold exterior
  split
  next h =>
    rw [thin_eq (a:=c) (T:=T) (fun u => e (by simp [h,u])),g.right_out]
  next h => rw [thin_eq h,g.left_out]

theorem local_test (t : T.Best) :
    compatible (T.base a) a.2 (hit (T.val a) 6) (T.offer a.rev) (T.offer a)
      (T.offer c.rev) (T.thin a.rev) (T.thin c) := by
  have j : T.val a.rev=T.val b := congrArg deg g.neighbor
  unfold compatible
  split
  · rfl
  next e =>
    simp only [g.known_outer e,thin_four g.first.rev,thin_four g.last,thin_six g.first.rev,
      thin_six g.last,j,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq]
    refine ⟨⟨?_,g.triangle_test t (by omega)⟩,?_⟩
    · by_cases y : T.val b=4
      · exact Or.inl (Or.inl y)
      by_cases z : T.val c=4
      · exact Or.inl (Or.inr z)
      have u : T.free b := ⟨y,fun q => z ((congrArg deg g.rotate.neighbor).symm.trans q)⟩
      rw [<-g.offer];exact Or.inr (free_apart g.middle u)
    · by_cases m : (T.thin a.rev).isEmpty
      · exact Or.inl (Or.inl m)
      by_cases n : (T.thin c).isEmpty
      · exact Or.inl (Or.inr n)
      right
      rw [thin_eq m,thin_eq n,g.left_out,g.right_out,g.left_bit,g.right_bit,
        g.left_far,g.right_far]
      exact ⟨⟨rfl,rfl⟩,g.remote t⟩
end Triple

theorem local_step (ha : T.ok a) (t : T.Best) :
    compatible (T.base a) a.2 (hit (T.val a) 6) (T.offer a.rev) (T.offer a)
      (T.offer (T.spin a)) (T.thin a.rev) (T.thin (T.spin a).rev) := by
  have j := (triple ha).local_test t
  rwa [rev_side] at j
end


end Net
end Crown.Frame
