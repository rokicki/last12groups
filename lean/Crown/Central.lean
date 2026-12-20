import Crown.Identify
/-! The selected zero triangles. Every corner is a rectangle or
one exceptional tag, and at most one is the latter. -/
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


def Rect (T : Net F) (a : Ray) := T.star a=rectangle (T.base a) a.2
def inner (T : Net F) (a : Ray) := T.central a ∧ T.Rect a

theorem Rect.val6 (p : T.Rect a) : T.val a=6 := by
  rw [<-star_len,show T.star a=_ from p,rect_length]

theorem Rect.tag (p : T.Rect a) : T.qID a=rectangleID := by
  rw [qID,guest,host,cutStar,star_len,ite_eq_left (Nat.le_of_eq p.val6),show T.star a=_ from p,
    rectangle_tag]

theorem high_tag (_ha : T.ok a) (q : T.qID a= -1) : (T.guest a).tag= -1 := by
  rw [qID,cornerID] at q
  split at q
  · exact q
  next => rw [Int.ofNat_eq_natCast] at q;omega

theorem central.data (p : T.central a) :
    T.ink a=.o ∧ T.offer a.rev=same (nextCol (!a.2) (T.base a)) ∧
    T.offer (T.spin a)=same (nextCol a.2 (T.base a)) := by
  have h := (Bool.and_eq_true_iff.mp p.2).1
  simp only [Corner.specialFrame,cornerData,Bool.and_eq_true,beq_iff_eq] at h
  exact ⟨h.1.1.1,h.2,h.1.2⟩

theorem central.zero (p : T.central a) : T.offer a=.one .o := by
  rw [offer_plain p.1,p.data.1]

theorem central.rect (p : T.central a) (ha : T.ok a) (r : recognizers)
    (q : T.qID a=rectangleID) : T.Rect a := by
  have h := (qID_pos ha).mp (by rw [q];decide)
  have u := p.1.1.1
  have w := ha.size
  have z : T.val a=2*(T.home a).length := rfl
  have y : T.val a=6 := by omega
  have k := star_mem ha (by rw [y];decide)
  rw [y,stars,ite_eq_right (by decide : ¬6=4)] at k
  exact identify r k ((star_now ha).trans p.zero) ((star_was ha).trans p.data.2.1)
    (by rw [<-spin_star ha,star_now ha.spin,p.data.2.2]) q

theorem central.side (p : T.central a) (ha : T.ok a) : T.central (T.side a) :=
  (triple ha).rotate.rotate.center_turn.mp p

theorem central.next (p : T.central a) (ha : T.ok a) : T.central (T.rimRay a) :=
  (triple ha).center_turn.mpr p

theorem Triple.hot_cases (g : T.Triple a b c) (p : T.central a) (r : recognizers) :
    (T.Rect a ∧ T.Rect b ∧ T.Rect c) ∨ (T.qID a= -1 ∧ T.Rect b ∧ T.Rect c) ∨
    (T.Rect a ∧ T.qID b= -1 ∧ T.Rect c) ∨ (T.Rect a ∧ T.Rect b ∧ T.qID c= -1) := by
  have k := (Bool.and_eq_true_iff.mp p.2).2
  simp only [g.describe,hot,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at k
  have u := g.center_turn.mpr p
  have v := g.rotate.center_turn.mpr u
  have x := p.rect g.first r
  have y := u.rect g.middle r
  have z := v.rect g.last r
  grind

theorem central.four (p : T.central a) (_ha : T.ok a) : T.val (T.cap a)=4 := by
  have y : ¬T.plain a.rev :=
    (paired T a.rev).mp (by rw [p.data.2.1,same,twin_pair])
  exact Classical.byContradiction (fun e => y ⟨p.1.1.rev,e⟩)

theorem central.own (p : T.central a) (ha : T.ok a) :
    T.offer (T.cap a)=same (T.base (T.cap a)) := by
  rw [cap,offer_side ha.rev,p.data.2.1,<-show T.base (T.side a)=nextCol (!a.2) (T.base a) from
    (triple ha).shade]
  rw [show T.base (T.side a.rev)=T.base (T.side a) from (triple ha).other]
end


end Net
end Crown.Frame
