import Crown.CapTest
/-! Reading the face across the edge between two consecutive neighbors. -/
namespace Crown.Frame
open List Col
open Class12 (D Row Rows Paint par par_perm Integral Exact roll roll_perm
  Motion Rotates Rotations on_set injective_on map_extends nodup_cons_parts
  row_sub allperm par_point par_map par_xor par_agree)
variable {d : Job} {F : Frame d} {u : F.Names} {P Q : Rows} {r s : Row} {n : Int}


def Star.leftOut (l : Star) := Star.was (unroll l)
def Star.rightOut (l : Star) := Star.now (roll l)
def Star.leftBit (l : Star) := Star.flag (unroll (unroll l))
def Star.rightBit (l : Star) := Star.flag (roll (roll l))
def Star.leftFar (l : Star) := Star.was (unroll (unroll l))
def Star.rightFar (l : Star) := Star.now (roll (roll l))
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

namespace Triple
variable (g : T.Triple a b c)
include g

theorem before : T.prev a.rev = b :=
  spin_inj g.first.rev.prev g.middle ((spin_prev g.first.rev).trans g.spoke.symm)

theorem toward : T.spin c = b.rev := g.rotate.spoke
theorem side_rev : T.spin a = c.rev := g.rotate.rotate.spoke

theorem left_out : Star.leftOut (T.star a.rev) = T.offer b.rev := by
  rw [Star.leftOut,<-prev_star g.first.rev,g.before,star_was g.middle]

theorem left_far : Star.leftFar (T.star a.rev) = T.offer (T.prev b).rev := by
  rw [Star.leftFar,<-prev_star g.first.rev,g.before,<-prev_star g.middle,star_was g.middle.prev]

theorem left_bit : Star.leftBit (T.star a.rev) = (T.val (T.cap b)==4) := by
  rw [Star.leftBit,<-prev_star g.first.rev,g.before,<-prev_star g.middle,star_flag g.middle.prev]
  have k : T.home (T.prev b).rev = T.home (T.cap b) := (triple g.middle.rev).rotate.neighbor
  rw [val,k];rfl

theorem right_out : Star.rightOut (T.star c) = T.offer b.rev := by
  rw [Star.rightOut,<-spin_star g.last,g.toward,star_now g.middle.rev]

theorem right_far : Star.rightFar (T.star c) = T.offer (T.cap b).rev := by
  rw [Star.rightFar,<-spin_star g.last,g.toward,<-spin_star g.middle.rev,
    star_now g.middle.rev.spin,cap,rev_side]

theorem right_bit : Star.rightBit (T.star c) = (T.val (T.cap b)==4) := by
  rw [Star.rightBit,<-spin_star g.last,g.toward,<-spin_star g.middle.rev,
    star_flag g.middle.rev.spin];rfl

theorem remote (t : T.Best) :
    triangleTest (T.base a) (!a.2) (T.offer b.rev) (T.offer a)
      (T.offer (T.prev b).rev) (T.offer (T.cap b).rev)
      (hit (T.val b) 6 + hit (T.val c) 6) := by
  have h : T.Triple b.rev (T.prev b) (T.cap b) := triple g.middle.rev
  have q := h.rotate.rotate
  have f : T.base (T.cap b)=T.base a := g.rotate.other
  have k : T.val b.rev=T.val c := congrArg deg g.rotate.neighbor
  have w : 0 ≤ hit (T.val (T.cap b)) 6 := by unfold hit;split <;> decide
  have r : T.val (T.prev b)=T.val b := prev_val g.middle
  have v := q.triangle_test t (s:=hit (T.val b) 6 + hit (T.val c) 6) (by rw [k,r];omega)
  rw [f,cap,side_snd,Ray.rev_snd,Ray.rev_rev,<-g.same,g.offer,offer_side g.middle.rev] at v
  exact v
end Triple
end


end Net
end Crown.Frame
