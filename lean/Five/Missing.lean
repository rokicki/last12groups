import Five.Request

/-! A missed receipt at exactly the corner needed by a group
would give two records ruled out by the combined group view. -/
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

variable {z : Demand} {x₀ y₀ : Ray}

def requested (T : Net five) (C : Registry) (P : Fees) (z : Demand) :=
  (T.bundle C z.1).request P z.2

def received (T : Net five) (C : Registry) (P : Fees) (x : Clip) :=
  let w := T.elbow C (T.locate true x)
  match x.1 with
  | .low l =>
    let b := T.bundle C l
    P.receipt (peek b.q x.2.1) (b.past x.2).2 x.2.2 w
  | .high _ _ => P.rimFee w

def Layout.deposit (A : Layout T C) (P : Fees) (a : Ray) :=
  T.received C P (A.lookup true a)

theorem Layout.deposit_pos (A : Layout T C) (P : Fees) (a : Ray) : 0 ≤ A.deposit P a := by
  simp only [Layout.deposit,received]
  split
  · exact P.receipt_pos _ _ _ _
  · exact P.rim_pos _

theorem Layout.Has.deposit (g : A.Has o p) (t : T.Ready C) (P : Fees) :
    A.deposit P (T.spot true o.members p) = T.received C P (o,p) := by
  rw [Layout.deposit,g.lookup t]

theorem Fits.endpoint (h : T.Fits l p) (q : T.Batch C l) (t : T.Ready C)
    (k : a = T.spot true l p ∨ a = T.spin (T.spot true l p)) :
    ∃ u, T.Fits l u ∧ (u=p ∨ u=(T.bundle C l).past p) ∧ T.pointed l u = a := by
  have y := h.back q t
  rw [spot,ite_eq_left rfl,turnRay] at k
  by_cases u : (peek l p.1).2
  · rw [ite_eq_left u,spin_prev (h.ok q t)] at k
    rcases k with f|f
    · refine ⟨_,h.past C,.inr rfl,?_⟩
      rw [y,u,f];rfl
    · exact ⟨_,h,.inl rfl,f.symm⟩
  · rw [ite_eq_right u] at k
    rcases k with f|f
    · exact ⟨_,h,.inl rfl,f.symm⟩
    · refine ⟨_,h.past C,.inr rfl,?_⟩
      rw [y,Bool.eq_false_iff.mpr u,f];rfl

theorem Covers.paid_here (s : Covers A S) (t : T.Ready C) (q : rimTest C P S)
    (g : A.Owes z) (pos : 0<T.requested C P z)
    (h : A.Has (.low l) p) (e : T.spot true l p = T.receive z) :
    (T.bundle C l).except P p = false := by
  apply Bool.eq_false_iff.mpr
  intro b
  have f : T.Fits l p := h.2
  have j : (T.pointed z.1 z.2.1).rev = T.spot true l p ∨
      (T.pointed z.1 z.2.1).rev = T.spin (T.spot true l p) := by
    rw [e]
    exact (g.sides t).imp And.left And.right
  obtain ⟨u,a,r,x⟩ := f.endpoint h.low t j
  have m := missed_mem (s.low _ h.1) ((T.fits_iff C l p).mpr f) b r
  have y := billed_mem (j:=z.2) (s.low _ g.1)
    (by rw [Bundle.n,bundle,strips_len];exact g.2) pos
  rw [g.knot t] at y
  rw [f.angle h.low t,e] at m
  have w := (g.ends t).1.posted g.batch
  obtain ⟨_,o⟩ := w.pin t
  have i := a.pin h.low t
  rw [x] at i
  have d := no_skip q y m (by rw [o.raw,i.raw,naked_rev,Int.neg_neg])
  rw [w.not_denied t i] at d;contradiction

theorem Covers.reimbursed (s : Covers A S) (t : T.Ready C) (q : rimTest C P S)
    (g : A.Owes z) :
    T.requested C P z ≤ A.deposit P (T.receive z) := by
  by_cases u : 0 < T.requested C P z
  · obtain ⟨o,p,h,e⟩ := A.point t true (g.ok t)
    rw [requested,Bundle.request,g.knot t,← e,h.deposit t]
    cases o with
    | high => exact Int.le_refl _
    | low l =>
      have b := s.paid_here t q g u h e
      simp only [received,Parcel.members,Fees.receipt,locate]
      unfold Bundle.except at b
      rw [ite_eq_right (Bool.eq_false_iff.mp b)];exact Int.le_refl _
  · exact Int.le_trans (Int.le_of_not_gt u) (A.deposit_pos _ _)

end


end Net
end Crown.Frame
