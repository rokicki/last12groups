import Five.Telescope
import Five.AngleSum

/-! The budget bound for every vertex of degree at least eight. -/
namespace Crown.Frame.Sight
open List Col
variable {α : Type} {u v : Nat} {c : Col} {s t : Tone}

open Class12 (roll)

variable {P : Fees} {C : Registry} {S : Stock} {b : Bundle} {p : Pin} {G : Graph} {e : Line}

variable {s : Loop} {k : Nat} {x y z : Int} {a d i j : Nat}

variable {n : Nat} {l : List Arc} {r : Arc}

def graphTest (C : Registry) (P : Fees) (G : Graph) :=
  if G.j=0 then farTest C.bans (G.expand P) else mediumTest C P G

def highTest (C : Registry) (P : Fees) (S : Stock) := S.high.all (graphTest C P)

end Crown.Frame.Sight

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

theorem Ride.long_ok {G : Graph} (r : T.Ride C v j) (t : T.Ready C)
    (f : (T.trip C v j).Follows G) (u : G.j=0) (q : farTest C.bans (G.expand P)) :
    (T.trip C v j).expenses P ≤ allowance (T.val v.1) := by
  have y : j=0 := f.1.trans u
  have z := (r.long y).1
  refine far_bound r.closed f ?_ z q ?_ ?_
  · change T.val v.1 % 2 = 0;unfold val deg;omega
  · rw [r.long_tokens y]
    change T.val v.1 ≤ 24 → _
    exact fun e => token_balance r.ok (by omega) (by omega)
  · rw [r.long_tokens y]
    exact fun _ _ h => tokens_clear_from t r.ok h

theorem Covers.high_cost (s : Covers A S) (t : T.Ready C)
    (q : highTest C P S) (e : Parcel.high v j ∈ A.parts) :
    (T.trip C v j).expenses P ≤ allowance (T.val v.1) := by
  obtain ⟨G,k,f⟩ := s.high v j e
  have y := pass_case q k
  have r : T.Ride C v j := A.valid _ e
  unfold graphTest at y
  split at y
  next h => exact r.long_ok t f h y
  next h => exact r.medium_ok f h y

end


end Net
end Crown.Frame
