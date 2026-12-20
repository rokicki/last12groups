import Five.Conservation

/-! Add the group inequalities. Euler forces a strictly negative
total budget, contradicting conservation. -/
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

theorem sum_chunks {α β : Type} (l : List α) (f : α → List β) (w : β → Int) :
    ((l.flatMap f).map w).sum = (l.map (fun i => ((f i).map w).sum)).sum := by
  rw [flatMap_def,← sum_sets,map_map];rfl

theorem group_limit (T : Net five) (C : Registry) (l : List Reader) :
    ((T.owned (.low l)).map (budget unitFee)).sum = (T.bundle C l).limit := by
  rw [owned,Parcel.members,Bundle.limit,bundle,stripsOf,map_map,map_map]
  congr 1
  exact map_inj_left.mpr fun u _ => by rw [Function.comp_apply,Function.comp_apply,strip_size];rfl

theorem group_debits (T : Net five) (C : Registry) (P : Fees) (l : List Reader) :
    ((Parcel.low l).debits.map (T.requested C P)).sum = (T.bundle C l).requests P := by
  rw [Parcel.debits,map_map,Bundle.requests,show (T.bundle C l).n=l.length from T.strips_len C l]
  rfl

theorem Covers.group_cost (s : Covers A S) (t : T.Ready C)
    (q : lowTest P S) (u : highTest C P S) (h : o ∈ A.parts) :
    ((T.marksAt o).map (T.priceAt C P)).sum - (o.debits.map (T.requested C P)).sum ≤
      ((T.owned o).map (budget unitFee)).sum := by
  cases o with
  | low l =>
    have b : T.Batch C l := A.valid _ h
    rw [price_low_sum t P b,group_debits,T.group_limit C];exact Sight.affordable q (s.low l h)
  | high v j =>
    have b : T.Ride C v j := A.valid _ h
    rw [price_high_sum t P b,Parcel.debits,map_nil,sum_nil,Int.sub_zero,owned,
      Parcel.members,map_cons,map_nil,map_cons,map_nil,sum_cons,sum_nil,Int.add_zero]
    exact s.high_cost t u h

theorem Covers.within (s : Covers A S) (t : T.Ready C)
    (q : lowTest P S) (u : highTest C P S) :
    A.netCost P ≤ (T.Z.map (budget unitFee)).sum := by
  rw [Layout.netCost,Layout.clips,Layout.debits,← sum_eq (A.covers.map (budget unitFee)),
    sum_chunks,sum_chunks,sum_chunks,← sum_minus]
  exact sum_less (fun _ h => s.group_cost t q u h)

theorem negative_budget (T : Net five) : (T.Z.map (budget unitFee)).sum < 0 := by
  have e : (T.Z.map deg).sum+6 ≤ 6*T.Z.length :=
    T.m.toMapPair.curvature T.m.nonzero T.rot
  rw [budget_sum,unitFee]
  omega

theorem Ready.impossible (t : T.Ready C) (q : budgetTest C P) (r : linksTest C P) : False := by
  obtain ⟨A⟩ := has_layout t
  have s := A.support t
  obtain ⟨b,a,h⟩ := budgets q
  obtain ⟨e,u⟩ := Bool.and_eq_true_iff.mp r
  have k := s.conserves t e a u
  have m := s.within t b h
  exact Int.not_lt_of_ge (Int.le_trans k m) T.negative_budget

end


end Net
end Crown.Frame

namespace Crown.Frame
open Sight

theorem class_five {C : Registry} {P : Fees}
    (f : ∀ T : Net five, T.Best → T.Avoids C.bans)
    (b : complete C.basis) (l : listTest C.tab) (w : Sight.collect C.base C.tab C.bans C.L)
    (k : keyTest C.L C.D) (d : C.extra) (q : budgetTest C P) (r : linksTest C P) :
    NoCharge five := by
  apply no_charge five_sep
  intro T t
  have e := f T t
  have x : T.Ready C := ⟨t,e,b,l,w,fun _ g => Net.key_exists t e b l w k g,d⟩
  exact x.impossible q r

end Crown.Frame
