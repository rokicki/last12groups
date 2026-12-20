import Crown.Landing
/-! A four can contribute to a selected patch on at most one spoke. -/
namespace Crown.Frame
open List Col
open Class12 (D Row Rows Paint par par_perm Integral Exact roll roll_perm
  Motion Rotates Rotations on_set injective_on map_extends nodup_cons_parts
  row_sub allperm par_point par_map par_xor par_agree)
variable {d : Job} {F : Frame d} {u : F.Names} {P Q : Rows} {r s : Row} {n : Int}

namespace One
open Net (hit)


def marksE (i : Col) (w : Star) : Int :=
  if Star.now w=same i then 1 else 0

theorem uniqueE {i : Col} {h : Bool} {w : Star} (k : w ∈ fourStars i h) :
    marksE i w+marksE i (roll w)+marksE i (roll (roll w))+marksE i (unroll w) ≤ 1 := by
  obtain ⟨s,_,m⟩ := mem_flatMap.mp k
  obtain ⟨t,_,rfl⟩ := mem_map.mp m
  cases i <;> cases h <;> cases s <;> cases t <;> decide +kernel
end One
end Crown.Frame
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


def halfUnit : Int := 50000000
def due (T : Net F) (a : Ray) := if T.val a=4 then halfUnit else 0
def fourFee (T : Net F) (B : Book) (a : Ray) := if T.val a=4 then T.dFee B a else 0
def selected (T : Net F) (B : Book) (a : Ray) :=
  if T.central a then T.surplus B (T.cap a) else 0
def portion (T : Net F) (B : Book) (a : Ray) :=
  marksE (T.base a) (T.star a)*T.surplus B a

variable {B : Book} {E : Ends}

theorem four_total (ha : T.ok a) (B : Book) :
    T.byFour (fun a => T.fourFee B a - T.due a) a=T.surplus B a := by
  simp only [byFour,fourFee,due,surplus,spin_val ha.spin,spin_val ha,prev_val ha]
  split
  · rw [fourSum,scale,halfUnit];omega
  · rfl

theorem surplus_next (ha : T.ok a) (B : Book) :
    T.surplus B (T.spin a) = T.surplus B a := by
  rw [surplus,surplus,spin_val ha]
  split
  next h => rw [show T.fourSum B (T.spin a)=T.fourSum B a from byFour_next ha h (T.dFee B)]
  rfl

theorem portion_bound (ha : T.ok a) (h : T.Receipts B E) :
    T.byFour (T.portion B) a ≤ T.surplus B a := by
  have r := surplus_next ha.prev B
  rw [spin_prev ha] at r
  simp only [byFour,portion,surplus_next ha.spin,surplus_next ha,<-r,
    spin_base ha.spin,spin_base ha,prev_base ha,spin_star ha.spin,spin_star ha,prev_star ha]
  by_cases v : T.val a=4
  · rw [<-Int.add_mul,<-Int.add_mul,<-Int.add_mul]
    simpa only [Int.one_mul] using
      Int.mul_le_mul_of_nonneg_right (uniqueE (star_four ha v)) (h.gain ha)
  · simp [surplus,v]

theorem Receipts.four_total (h : T.Receipts B E) :
    T.total (T.selected B) ≤ T.total (T.fourFee B) - T.total T.due := by
  have x : T.total (T.selected B) ≤ T.total (T.portion B) := by
    rw [<-T.total_cap (T.portion B)]
    apply total_le
    intro a ha
    rw [selected,portion,marksE,star_now ha.cap]
    split
    next q => rw [ite_eq_left (q.own ha),Int.one_mul];omega
    · split
      · rw [Int.one_mul];exact h.gain ha.cap
      · rw [Int.zero_mul];omega
  have j : T.total (T.byFour (T.portion B)) ≤ T.total (T.surplus B) :=
    total_le (fun _ ha => portion_bound ha h)
  have y : T.total (T.byFour (fun a => T.fourFee B a-T.due a))=T.total (T.surplus B) :=
    total_eq (fun _ ha => Net.four_total ha B)
  rw [total_four,total_sub] at y
  rw [total_four] at j
  omega
end


end Net
end Crown.Frame
