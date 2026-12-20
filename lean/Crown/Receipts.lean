import Crown.Relief
/-! Receipt functions on oriented faces and fours. -/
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


def faceSum (T : Net F) (B : Book) (a : Ray) :=
  T.qFee B a + T.qFee B (T.rimRay a) + T.qFee B (T.side a)

def credit (T : Net F) (B : Book) (a : Ray) :=
  if T.plain a then T.faceSum B a else 0

def surplus (T : Net F) (B : Book) (a : Ray) :=
  if T.val a=4 then T.fourSum B a-2*scale else 0

def extension (T : Net F) (B : Book) (a : Ray) :=
  if T.inner a then T.credit B (T.outerZero a) + T.bonus B (T.entryRay a) +
    T.bonus B (T.rightRay a) else 0

def patch (T : Net F) (B : Book) (a : Ray) :=
  T.qFee B a + T.dFee B (T.e1 a) + T.dFee B (T.e2 a) +
    T.dFee B (T.cap (T.side a)) + T.dFee B (T.e3 (T.side a)) +
    T.extension B a + T.relief B a - 2*scale

structure Receipts (T : Net F) (B : Book) (E : Ends) : Prop where
  best : T.Best
  entries : T.Funded B
  plain : allPlains B
  four : allFours B E
  rim : allRims B E
  rect : recognizers

variable {B : Book} {E : Ends}

theorem Receipts.ordinary (w : T.Receipts B E) (ha : T.ok a)
    (h : ¬T.central a) : 0≤T.credit B a := by
  rw [credit];split
  next v => exact ((triple ha).plain_bill w.best w.plain w.entries.plain v).2 h
  · exact Int.le_refl _

theorem Receipts.gain (w : T.Receipts B E) (ha : T.ok a) : 0≤T.surplus B a := by
  rw [surplus];split
  next v => have := (four_bill ha v w.best w.four w.entries.pair).1;omega
  · exact Int.le_refl _

theorem inner.left_cost (k : T.inner a) (ha : T.ok a) (B : Book) :
    B.extra (T.patchKey a,T.link (T.rightRay a)) ≤
      T.dFee B (T.e2 a)+T.qFee B (T.leftRay a)+T.bonus B (T.entryRay a) := by
  have t := bonus_bound (k.eligible_left ha) B
  have r : T.val (T.spin (T.entryRay a)).rev=4 := by
    rw [(e2_triple ha).spoke,Ray.rev_rev,k.1.e2_val ha]
  have z : T.plain (T.leftRay a) := (k.2.plain_outer ha).side ha.outerZero
  rw [k.enter ha,threeFees,pair_spent ha.entryRay r,hidden_spent r,(e2_triple ha).spoke,
    rect_left ha k.2,Ray.rev_rev,plain_spent z,Int.add_zero] at t
  exact t

theorem Triple.right_cost (g : T.Triple a b c) (k : T.inner a) (B : Book) :
    B.extra (T.link (T.rightRay a),T.patchKey c) ≤
      T.qFee B (T.rightRay a)+T.dFee B (T.e3 c)+T.bonus B (T.rightRay a) := by
  have t := bonus_bound (g.eligible_right k) B
  have r : T.val (T.spin (T.outerZero a).rev).rev=4 := by
    rw [g.rect_right k.1,Ray.rev_rev]
    exact (g.rotate.rotate.center_turn.mp k.1).e3_val g.last
  have z := (outer_triple g.first).plainB (k.2.plain_outer g.first)
  rw [g.leave k,threeFees,plain_spent z,(outer_triple g.first).spoke,
    pair_spent g.first.outerZero.rev r,hidden_spent r,
    g.rect_right k.1,Ray.rev_rev,Int.add_zero] at t
  exact t
end


end Net
end Crown.Frame
