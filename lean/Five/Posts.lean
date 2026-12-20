import Five.Partial

/-! A real low posting identifies the group and a position in it.
Reversal may lead into any other group or singleton. -/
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

def Posted (T : Net five) (C : Registry) (a : Ray) (r : Post) :=
  ∃ l, T.Batch C l ∧ T.Fits l r.pin ∧ T.pointed l r.pin = a ∧ T.labelsOf C l = r.group

theorem Fits.posted (h : T.Fits l p) (q : T.Batch C l) :
    T.Posted C (T.pointed l p) ((T.bundle C l).post p) :=
  ⟨l,q,h,rfl,rfl⟩

theorem Posted.pin (g : T.Posted C a r) (t : T.Ready C) :
    ∃ d, T.OnPin C a r.idAt d := by
  obtain ⟨l,q,h,rfl,e⟩ := g
  rw [Post.idAt,← e];exact ⟨_,h.pin q t⟩

theorem Posted.not_denied (g : T.Posted C a r) (t : T.Ready C) (y : T.OnPin C a.rev u d) :
    r.denies C u = false := by
  obtain ⟨l,q,h,rfl,e⟩ := g
  rw [Post.denies,Post.many,← e]
  by_cases z : l.length=1
  · simp [labelsOf,z]
  rw [q.adjoin t z h.1 y.rose,Bool.and_false]

theorem Posted.agree (g : T.Posted C a r) (h : T.Posted C a.rev s) (t : T.Ready C) :
    conflicts C (rejected C) r s = false := by
  obtain ⟨_,p⟩ := g.pin t
  obtain ⟨_,q⟩ := h.pin t
  have y := h.not_denied (u:=r.idAt) t (d:=_) (by rw [Ray.rev_rev];exact p)
  have u := Safe.verified t _ _ _ _ _ p q
  simp [conflicts,g.not_denied t q,y,u]

theorem stub_ticket (t : T.Ready C) (ha : T.ok a) : stub (T.ticket C.D a) = T.naked C a := by
  have e : decide (0 < T.ticket C.D a) = a.2 := by
    apply Bool.eq_iff_iff.mpr
    have u := t.coded.signs ha
    have n := t.coded.nonzero ha
    rw [decide_eq_true_eq]
    cases hd : a.2 <;> simp [hd] at u ⊢ <;> omega
  rw [stub,e,unsigned,ticket_abs,number,mainIndex,naked]

theorem raw_positive (t : T.Ready C) (ha : T.ok a) (e : a.2=true) : 0<T.naked C a := by
  rw [naked,signed,ite_eq_left e,Int.natCast_pos]
  exact (t.coded a ha).2

end


end Net
end Crown.Frame
