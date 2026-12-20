import Crown.Junction
/-! Interior sixes use exactly their own unspent budget. -/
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


def spent (T : Net F) (B : Book) (a : Ray) := ((T.fan (T.home a)).map (T.spend B)).sum
def relief (T : Net F) (B : Book) (a : Ray) := if T.inner a then -T.spent B a else 0

variable {B : Book}

theorem plain_spent (p : T.plain a) (B : Book) : T.ordinary B a=T.qFee B a := by
  rw [ordinary,ite_eq_left p.1,ite_eq_right (show T.val (T.spin a).rev≠4 from p.2)]

theorem pair_spent (ha : T.ok a) (p : T.val (T.spin a).rev=4) (B : Book) :
    T.ordinary B a=T.dFee B (T.spin a).rev := by
  have u : T.free a := by
    exact ⟨by rw [<-spin_val ha,<-spin_val ha.spin];exact (nonfour_next ha.spin p).1,fun x =>
      one_small ha.side p ((congrArg deg (next_vertex ha)).trans x)⟩
  rw [ordinary,ite_eq_left u,ite_eq_left p]

theorem hidden_spent (u : T.val a.rev=4) (B : Book) : T.ordinary B a=0 := by
  rw [ordinary,ite_eq_right (fun v => v.2 u)]

theorem Rect.spent (p : T.Rect a) (ha : T.ok a) (B : Book) :
    T.spent B a=((T.ring a).map (T.ordinary B)).sum := by
  rw [Net.spent,<-sum_eq (ha.read.1.map _)]
  congr 1
  apply map_congr_left
  intro b w
  obtain ⟨hb,x⟩ := on_ring ha w
  rw [spend,p.no_bonus ha hb x,Int.add_zero]

theorem Triple.inner_sum (g : T.Triple a b c) (k : T.inner a) (B : Book) :
    T.spent B a=T.qFee B a+T.dFee B (T.cap c)+T.qFee B (T.outerZero a)+T.dFee B (T.e1 a) := by
  have ha := g.first
  have w : T.val (T.spin (T.spin a)).rev=4 := by
    rw [<-g.cap_rev,Ray.rev_rev];exact (g.rotate.rotate.center_turn.mp k.1).four g.last
  have x : T.val (T.spin (T.spin (T.outerZero a))).rev=4 := by
    rw [k.2.fifth ha,<-e1_eq ha,e1,spin_val ha.cap];exact k.1.four ha
  rw [k.2.spent ha,ring,k.2.val6]
  change T.ordinary B a + (T.ordinary B (T.spin a) +
    (T.ordinary B (T.spin (T.spin a)) + (T.ordinary B (T.outerZero a) +
    (T.ordinary B (T.spin (T.outerZero a)) +
    (T.ordinary B (T.spin (T.spin (T.outerZero a)))+0)))))=_
  rw [plain_spent k.1.1,pair_spent ha.spin w,hidden_spent w,
    plain_spent (k.2.plain_outer ha),pair_spent ha.outerZero.spin x,hidden_spent x,
    <-g.cap_rev,Ray.rev_rev,k.2.fifth ha,<-e1_eq ha]
  omega
end


end Net
end Crown.Frame
