import Five.HighPost
import Five.AngleSum

/-! At the ends of an external edge the basic prices cancel,
and the supplementary prices have nonnegative sum. -/
namespace Crown.Frame.Sight
open List Col
variable {α : Type} {u v : Nat} {c : Col} {s t : Tone}

open Class12 (roll)

variable {P : Fees} {C : Registry} {S : Stock} {b : Bundle} {p : Pin} {G : Graph} {e : Line}


theorem compare_positive {l : List Charge} {a b : Charge} {N : Blocks}
    (h : compareEnds C N l) (i : a ∈ l) (j : b ∈ l)
    (g : b.code = -a.code) (e : 0 < a.code) (u : mismatch C N a b=false) :
    0 ≤ a.cost+b.cost := by
  have r := pass_case h i
  have f := collect_mem j Charge.code Charge.cost
  have m := index_mem Charge.code j
  rw [g] at f m
  simp only [Bool.or_eq_true,decide_eq_true_eq] at r
  rcases r with (z|z)|z
  · omega
  · have := f.bound z;omega
  have k := pass_case z m
  simpa [u] using k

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
variable {r s : Post} {d : Bool} {m n : Charge}

def chargeFor (T : Net five) (C : Registry) (P : Fees) (x : Clip) :=
  match x.1 with
  | .low l => (T.bundle C l).chargeAt P x.2
  | .high _ j =>
    highCharge P j (if j=0 then 0 else x.2.2) (T.ticket C.D (T.markedRay x))

def spokePay (T : Net five) (C : Registry) (P : Fees) (x : Clip) :=
  if encloses x.1 x.2 then 0 else
    P.edge (T.ticket C.D (T.markedRay x)) + (T.chargeFor C P x).cost

def Layout.spend (A : Layout T C) (P : Fees) (a : Ray) :=
  T.spokePay C P (A.lookup false a)

theorem Layout.Has.charge (g : A.Has o p) (t : T.Ready C) (P : Fees) :
    T.Correct C (T.pointed o.members p) (T.chargeFor C P (o,p)) := by
  cases o with
  | low l =>
    have k : T.Fits l p := g.2
    refine ⟨?_,k.posted g.low⟩
    change stub ((T.bundle C l).w p) = T.naked C (T.pointed l p)
    rw [k.code g.low t,stub_ticket t (k.ok g.low t)]
  | high v j =>
    refine ⟨stub_ticket t (g.ok t),?_⟩
    rw [g.high_point];exact g.high.high_post _

theorem Covers.charge (s : Covers A S) (g : A.Has o p) (z : encloses o p=false) (P : Fees) :
    T.chargeFor C P (o,p) ∈ charges P S := by
  cases o with
  | low l => exact low_charge (s.low l g.1) (g.is_out z)
  | high v j =>
    obtain ⟨G,f,h,y⟩ := s.high v j g.1
    have b := high_charge (P:=P) f (y _ g.high_zero.2)
    have e : j=G.j := h
    rw [← e,Ride.pos_at,Ride.code,← g.high_point] at b
    exact b

theorem Layout.Has.spending (g : A.Has o p) (t : T.Ready C) (P : Fees) :
    A.spend P (T.pointed o.members p) =
      if encloses o p then 0 else P.edge (T.ticket C.D (T.pointed o.members p)) +
        (T.chargeFor C P (o,p)).cost := by
  have e : A.lookup false (T.pointed o.members p)=(o,p) := g.lookup t false
  rw [Layout.spend,e];rfl

theorem Covers.edge_pair (s : Covers A S) (t : T.Ready C) (q : edgeTest C P S)
    (ha : T.ok a) (e : a.2=true) : 0 ≤ A.spend P a + A.spend P a.rev := by
  obtain ⟨o,p,g,rfl⟩ := A.find t ha
  by_cases k : encloses o p
  · obtain ⟨v,h,j,r⟩ := g.partner t k
    rw [← r,g.spending t,h.spending t,ite_eq_left k,ite_eq_left j];decide
  have y := Bool.eq_false_iff.mpr k
  obtain ⟨b,u,h,r⟩ := A.find t ha.rev
  have j := g.external h t r y
  have x := g.charge t P
  have v := h.charge t P
  rw [r] at v
  have m := compare_positive q (s.charge g y P) (s.charge h j P)
    (by rw [v.1,x.1,naked_rev]) (by rw [x.1];exact raw_positive t ha e) (x.agree v t e)
  rw [← r,g.spending t,h.spending t,ite_eq_right k,ite_eq_right (Bool.eq_false_iff.mp j),
    r,ticket_rev,P.edge_neg (t.coded.nonzero ha)]
  omega

theorem Covers.edge_sum (s : Covers A S) (t : T.Ready C) (q : edgeTest C P S) :
    0 ≤ T.total (A.spend P) := both_ends (fun _ h e => s.edge_pair t q h e)

end


end Net
end Crown.Frame
