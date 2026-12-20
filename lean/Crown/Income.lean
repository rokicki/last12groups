import Crown.BonusTotal
/-! Summing all patch receipts. -/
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


def nearPaid (T : Net F) (B : Book) (a : Ray) :=
  if T.central a then T.dFee B (T.e1 a)+T.dFee B (T.e2 a)-2*scale else 0
def farPaid (T : Net F) (B : Book) (a : Ray) :=
  if T.central a then T.dFee B (T.cap a)+T.dFee B (T.e3 a) else 0
def earned (T : Net F) (B : Book) (a : Ray) :=
  if T.central a then T.patch B a else 0

variable {B : Book} {E : Ends}

theorem two_parts (ha : T.ok a) (B : Book) :
    T.nearPaid B a + T.farPaid B a = T.selected B a := by
  rw [nearPaid,farPaid,selected]
  split
  next h =>
    rw [surplus,ite_eq_left (h.four ha),fourSum,prev4 ha.cap (h.four ha)]
    unfold e3 e2 e1
    omega
  · rfl

theorem central_side (ha : T.ok a) : T.central (T.side a) ↔ T.central a :=
  (triple ha).rotate.rotate.center_turn.symm

theorem earnings (ha : T.ok a) (B : Book) :
    T.earned B a = T.centerFee B a + T.nearPaid B a + T.farPaid B (T.side a)
      + T.extension B a + T.relief B a := by
  rw [earned,centerFee,nearPaid,farPaid,propext (central_side ha)]
  split
  · rw [patch];omega
  next k =>
    have e : ¬T.inner a := fun y => k y.1
    rw [extension,relief,ite_eq_right e,ite_eq_right e]
    rfl

theorem total_earned (T : Net F) (B : Book) :
    T.total (T.earned B) = T.total (T.centerFee B) + T.total (T.selected B)
      + T.total (T.extension B) + T.total (T.relief B) := by
  have r : T.total (fun a => T.nearPaid B a + T.farPaid B a)=T.total (T.selected B) :=
    total_eq (fun _ ha => two_parts ha B)
  have s : T.total (T.earned B)=_ := total_eq (fun _ ha => earnings ha B)
  rw [total_add] at r
  rw [s,total_add,total_add,total_add,total_add,total_side T (T.farPaid B)]
  omega

theorem Receipts.taken (w : T.Receipts B E) :
    0 ≤ T.total (T.earned B) := by
  apply face_pos
  intro a ha
  have g : T.Triple a (T.rimRay a) (T.side a) := triple ha
  simp only [byFace,earned,g.center_turn,central_side ha]
  split
  next h => exact g.patch_sum h w
  · exact Int.le_refl _

theorem ordinary_split (ha : T.ok a) (B : Book) :
    T.ordinary B a = T.faceFee B a + T.fourFee B (T.side a) := by
  by_cases u : T.val (T.spin a).rev=4
  · have h : ¬T.plain a := fun k => k.2 u
    rw [pair_spent ha u,faceFee,ite_eq_right h,fourFee,side,ite_eq_left u,Int.zero_add]
  rw [ordinary,faceFee,fourFee,plain,side,ite_eq_right u]
  simp [u]

theorem ordinary_total (T : Net F) (B : Book) :
    T.total (T.ordinary B)=T.total (T.faceFee B)+T.total (T.fourFee B) := by
  have r : T.total (T.ordinary B)=_ := total_eq (fun _ ha => ordinary_split ha B)
  rw [r,total_add,total_side T (T.fourFee B)]

def account (T : Net F) (B : Book) (a : Ray) :=
  T.spend B a + T.relief B a - T.due a

theorem Receipts.total (w : T.Receipts B E) : 0 ≤ T.total (T.account B) := by
  have u := w.taken
  rw [total_earned] at u
  have h := w.plain_total
  have j := w.four_total
  have k := T.extension_total B
  unfold account spend
  rw [total_sub,total_add,total_add,ordinary_total]
  omega
end


end Net
end Crown.Frame
