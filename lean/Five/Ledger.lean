import Five.RimSum
import Five.Budgets

/-! One price per position, with separate addresses for the edge
and the corner. Recover the grouped and high expressions. -/
namespace Crown.Frame
open List Col
open Class12 (D Row Rows Paint par par_perm Integral Exact roll roll_perm
  Motion Rotates Rotations on_set injective_on map_extends nodup_cons_parts
  row_sub allperm par_point par_map par_xor par_agree)

namespace Net
variable {T : Net five} {i j : D}
variable {a b c : Ray}

noncomputable section
open Classical

open Sight
variable {i0 : Col}
variable {sense : Bool} {axis : Col}

variable {k : Nat} {w : List Nat}

variable {i : Col} {h : Bool} {B : Bans}

variable {C : Registry} {H : Hub} {v u0 : Reader} {l : List Reader} {j : Nat}
variable {A : Layout T C} {p u : Pin} {o : Parcel}


variable {S : Stock} {P : Fees} {f : Bool} {x : Clip}

def chargeSlot (P : Fees) (s : Slot) := P.bandFee s.1 s.2

def priceAt (T : Net five) (C : Registry) (P : Fees) (x : Clip) :=
  T.spokePay C P x + (T.angleCost C P (T.locate true x) +
    T.tipCost C P (T.locate true x) + T.received C P x) + T.bandCost C P (T.markedRay x)

theorem price_low (t : T.Ready C) (P : Fees) (q : T.Batch C l) (h : T.Fits l p) :
    T.priceAt C P (.low l,p) = (T.bundle C l).cost P p := by
  have v : T.val (T.locate true (.low l,p)) ≤ 6 := by
    have w := q.listed t (peek_mem h.1)
    change T.val (T.turnRay _ (T.pointed l p)) ≤ 6
    rw [turn_val (h.ok q t),pointed,positioned,pace_val w.ok]
    exact w.low
  have i : T.locate true (.low l,p) = T.spot true l p := rfl
  have u : T.bandCost C P (T.markedRay (.low l,p)) =
      P.triple ((T.bundle C l).leftCode p) ((T.bundle C l).w p) ((T.bundle C l).rightCode p) :=
    congrArg (chargeSlot P) (h.slot q t).symm
  have e : T.spokePay C P (.low l,p) = (T.bundle C l).edge P p := by
    change (if inside l.length p then 0 else P.edge (T.ticket C.D (T.pointed l p)) +
       P.extra ((T.bundle C l).idAt p) (T.bundle C l).member) = _
    rw [Bundle.edge,← h.code q t,show (T.bundle C l).n=l.length from T.strips_len C l]
  rw [priceAt,Bundle.cost,e,u,Bundle.anglePay,h.angle q t,angleCost,tipCost,ite_eq_left v,i]
  rfl

theorem price_high (t : T.Ready C) (P : Fees) (r : T.Ride C v j) (h : k<T.val v.1) :
    T.priceAt C P (.high v j,(0,k)) = (T.trip C v j).bill P k := by
  let x : Clip := (.high v j,(0,k))
  have y : T.locate true x = T.turnRay v.2 (T.positioned v k) := rfl
  have l0 : ¬T.val (T.locate true x) ≤ 6 := by
    rw [y,positioned,turn_val (r.ok.pace _ _),pace_val r.ok]
    have := r.high;omega
  have a : T.spokePay C P x = (T.trip C v j).main P k := by
    rw [Sight.Loop.main,Sight.Loop.word,Ride.code,Ride.pos_at];rfl
  have b : T.bandCost C P (T.markedRay x) = (T.trip C v j).triple P k :=
    congrArg (chargeSlot P) (r.pocket (C:=C) h).symm
  have c : T.received C P x = P.rimFee (T.elbow C (T.locate true x)) := rfl
  change T.priceAt C P x = _
  rw [priceAt,a,b,c,angleCost,tipCost,ite_eq_right l0,Int.add_zero,y,
    Sight.Loop.bill,Sight.Loop.joint,Fees.joint,r.wrist t h]

theorem price_low_sum (t : T.Ready C) (P : Fees) (q : T.Batch C l) :
    ((T.marksAt (.low l)).map (T.priceAt C P)).sum = (T.bundle C l).expenses P := by
  rw [marksAt,map_map,Bundle.expenses,bundle,pos_ident]
  exact congrArg List.sum (map_inj_left.mpr fun _ h => price_low t P q (pos_iff.mp h))

theorem single_marks (T : Net five) (v : Reader) (j : Nat) :
    T.marksAt (.high v j) =
      (range (T.val v.1)).map (fun k => (Parcel.high v j,(0,k))) := by
  rw [marksAt,Parcel.members,positions,length_cons,length_nil,show range 1=[0] from rfl,
    flatMap_cons,flatMap_nil,append_nil,map_map]
  rfl

theorem price_high_sum (t : T.Ready C) (P : Fees) (r : T.Ride C v j) :
    ((T.marksAt (.high v j)).map (T.priceAt C P)).sum = (T.trip C v j).expenses P := by
  rw [single_marks,map_map,Sight.Loop.expenses]
  exact congrArg List.sum (map_inj_left.mpr fun _ h => price_high t P r (mem_range.mp h))

end


end Net
end Crown.Frame
