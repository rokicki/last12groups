import Five.Accounts

/-! The finite lists tested for conservation include every required
corner and every selected edge of the sphere. -/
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

theorem Layout.Has.turn (g : A.Has (.high v j) p) :
    T.spot true (Parcel.high v j).members p = T.turnRay v.2 (T.positioned v p.2) := by
  rw [spot,ite_eq_left rfl,g.high_point,g.high_zero.1];rfl

theorem Layout.Has.low_val (g : A.Has (.low l) p) (t : T.Ready C) :
    T.val (T.pointed l p) ≤ 6 := by
  have x0 := g.low.listed t (peek_mem g.2.1)
  rw [pointed,positioned,pace_val x0.ok];exact x0.low

theorem Layout.Has.high_val (g : A.Has (.high v j) p) :
    8 ≤ T.val (T.spot true (Parcel.high v j).members p) := by
  rw [g.turn,positioned,turn_val (g.high.ok.pace _ _),pace_val g.high.ok]
  exact g.high.high

namespace Covers
variable (s : Covers A S)
include s

theorem angle (t : T.Ready C) (ha : T.ok a)
    (u : T.val a ≤ 6 ∨ touches P.watch (T.elbow C a)) :
    T.elbow C a ∈ corners P S := by
  obtain ⟨o,p,g,e⟩ := A.point t true ha
  subst a
  cases o with
  | low l =>
    have y := corners_low (P:=P) (s.low l g.1) ((T.fits_iff C l p).mpr g.2)
    have k : T.Fits l p := g.2
    rw [k.angle g.low t] at y;exact y
  | high v j =>
    obtain ⟨G,y,f⟩ := s.high v j g.1
    have z := g.high_val
    have m := u.resolve_left (by omega)
    rw [g.turn,← g.high.wrist t g.high_zero.2] at m ⊢
    exact corners_high y g.high.closed f g.high_zero.2 m

theorem possible (t : T.Ready C) (P : Fees) (ha : T.ok a) :
    Potential P (corners P S) (T.elbow C a) := fun e => s.angle t ha (.inr e)

theorem pocket (t : T.Ready C) (ha : T.ok a) (m : P.marked (T.ticket C.D a)) :
    T.pocket C a ∈ bandSlots P S := by
  obtain ⟨o,p,g,rfl⟩ := A.find t ha
  cases o with
  | low l =>
    have k : T.Fits l p := g.2
    change P.marked (T.ticket C.D (T.pointed l p)) = true at m
    change T.pocket C (T.pointed l p) ∈ _
    rw [← k.slot g.low t]
    rw [← k.code g.low t] at m
    exact slots_low (s.low l g.1) ((T.fits_iff C l p).mpr k) m
  | high v j =>
    obtain ⟨G,y,f⟩ := s.high v j g.1
    rw [g.high_point,← g.high.pocket g.high_zero.2]
    rw [g.high_point,← Ride.code (j:=j)] at m
    exact slots_high y g.high.closed f g.high_zero.2 m

end Covers
end


end Net
end Crown.Frame
