import Five.Ledger

/-! Add the four conservation inequalities, over all directed
spokes and all corners. Group debits are subtracted once. -/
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

theorem Layout.spoke_sum (A : Layout T C) (t : T.Ready C) (P : Fees) :
    (A.clips.map (T.spokePay C P)).sum = T.total (A.spend P) := by
  have h := sum_eq ((A.locates t false).map (A.spend P))
  rw [map_map] at h
  refine Eq.trans (congrArg List.sum (map_inj_left.mpr ?_)) h
  intro x m
  rw [Function.comp_apply,Layout.spend,A.at_loc t false m]

theorem Layout.deposit_sum (A : Layout T C) (t : T.Ready C) (P : Fees) :
    (A.clips.map (T.received C P)).sum = T.total (A.deposit P) := by
  have h := sum_eq ((A.locates t true).map (A.deposit P))
  rw [map_map] at h
  refine Eq.trans (congrArg List.sum (map_inj_left.mpr ?_)) h
  intro x m
  rw [Function.comp_apply,Layout.deposit,A.at_loc t true m]

theorem Layout.angle_costs (A : Layout T C) (t : T.Ready C) (f : Ray → Int) :
    (A.clips.map (fun x => f (T.locate true x))).sum = T.total f := by
  have h := sum_eq ((A.locates t true).map f)
  rw [map_map] at h;exact h

theorem Layout.band_sum (A : Layout T C) (t : T.Ready C) (P : Fees) :
    (A.clips.map (fun x => T.bandCost C P (T.markedRay x))).sum =
      T.total (T.bandCost C P) := by
  have h := sum_eq ((A.all t).map (T.bandCost C P))
  rw [map_map] at h;exact h

def Layout.netCost (A : Layout T C) (P : Fees) :=
  (A.clips.map (T.priceAt C P)).sum - (A.debits.map (T.requested C P)).sum

theorem Covers.conserves (s : Covers A S) (t : T.Ready C)
    (e : edgeTest C P S) (q : angleTest C P S) (u : rimTest C P S) :
    0 ≤ A.netCost P := by
  have x := s.edge_sum t e
  obtain ⟨y,z⟩ := s.angle_sum t q
  have r := s.rim_sum t u
  unfold Layout.netCost priceAt
  rw [sum_plus,sum_plus,sum_plus,sum_plus,A.spoke_sum t,A.deposit_sum t,
    A.angle_costs t,A.angle_costs t,A.band_sum t]
  omega

end


end Net
end Crown.Frame
