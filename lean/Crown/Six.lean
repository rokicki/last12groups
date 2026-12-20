import Crown.Rectangle
/-! Coordinates at a rectangle. -/
namespace Crown.Frame
open List Col
open Class12 (D Row Rows Paint par par_perm Integral Exact roll roll_perm
  Motion Rotates Rotations on_set injective_on map_extends nodup_cons_parts
  row_sub allperm par_point par_map par_xor par_agree)
variable {F : Frame .C1} {u : F.Names} {P Q : Rows} {r s : Row} {n : Int}

namespace Net
variable {T : Net F} {i j : D}
variable {a b c : Ray}

noncomputable section
open Classical

open Crown.Frame.One


def outerZero (T : Net F) (a : Ray) := T.spin (T.spin (T.spin a))
def rightRay (T : Net F) (a : Ray) := T.rimRay (T.outerZero a)
def leftRay (T : Net F) (a : Ray) := T.side (T.outerZero a)

theorem ok.outerZero (ha : T.ok a) : T.ok (T.outerZero a) := ha.spin.spin.spin
theorem ok.rightRay (ha : T.ok a) : T.ok (T.rightRay a) := ha.outerZero.rim
theorem ok.leftRay (ha : T.ok a) : T.ok (T.leftRay a) := ha.outerZero.side
theorem outer_triple (ha : T.ok a) :
    T.Triple (T.outerZero a) (T.rightRay a) (T.leftRay a) := triple ha.outerZero

theorem outer_home (ha : T.ok a) : T.home (T.outerZero a)=T.home a := ha.loc 3

theorem Rect.return (p : T.Rect a) (ha : T.ok a) :
    T.spin (T.spin (T.spin (T.outerZero a)))=a := by
  have k := ha.read.2
  rw [p.val6] at k
  exact k

theorem Rect.fifth (p : T.Rect a) (ha : T.ok a) :
    T.spin (T.spin (T.outerZero a))=T.prev a :=
  spin_inj ha.outerZero.spin.spin ha.prev ((p.return ha).trans (spin_prev ha).symm)

theorem Rect.fourth (p : T.Rect a) (ha : T.ok a) :
    T.spin (T.outerZero a)=T.prev (T.prev a) :=
  spin_inj ha.outerZero.spin ha.prev.prev ((p.fifth ha).trans (spin_prev ha.prev).symm)

theorem Rect.zero (p : T.Rect a) (ha : T.ok a) :
    T.offer (T.outerZero a)=.one .o := by
  rw [<-star_now ha.outerZero,outerZero,spin_star ha.spin.spin,spin_star ha.spin,spin_star ha,
    show T.star a=_ from p];rfl

theorem Rect.plain_outer (p : T.Rect a) (ha : T.ok a) :
    T.plain (T.outerZero a) := is_plain ha.outerZero (by rw [p.zero ha];rfl)

theorem Rect.no_bonus (p : T.Rect a) (ha : T.ok a) (hb : T.ok b)
    (k : T.home b=T.home a) (B : Book) : T.bonus B b=0 := by
  rw [bonus]
  apply ite_eq_right
  intro u
  have x := u.1.form
  simp only [shape,Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at x
  have m := (p.shift ha hb k).2.1
  have n := (p.shift ha hb.spin.spin ((hb.loc 2).trans k)).2.1
  by_cases y : T.val (T.spin b).rev=4
  · exact m (by simpa [y] using x.1.1.2)
  have j : T.val (T.spin (T.spin b)).rev=4 := by
    have := x.1.1.1.2
    by_cases h : T.val (T.spin (T.spin b)).rev=4
    · exact h
    exact (this (Bool.eq_iff_iff.mpr (by simp [h,y]))).elim
  exact n (by simpa [j] using x.2)
end


end Net
end Crown.Frame
