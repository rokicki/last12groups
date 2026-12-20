import Five.Positions

/-! Look up both descriptions of each occurrence. The reverse
of an interior spoke is another interior spoke. -/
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


def Layout.Has (A : Layout T C) (o : Parcel) (p : Pin) :=
  o ∈ A.parts ∧ T.Fits o.members p

theorem has_iff : (o,p) ∈ A.clips ↔ A.Has o p := by
  simp [Layout.clips,marksAt,Layout.Has,pos_iff]

theorem Layout.find (A : Layout T C) (t : T.Ready C) (ha : T.ok a) :
    ∃ o p, A.Has o p ∧ T.pointed o.members p = a := by
  obtain ⟨⟨o,p⟩,k,h⟩ := mem_map.mp ((A.all t).symm.subset (in_rays.mpr ha))
  exact ⟨_,_,has_iff.mp k,h⟩

theorem Layout.Has.unique {b : Parcel} (h : A.Has o p) (g : A.Has b u) (t : T.Ready C)
    (e : T.pointed o.members p = T.pointed b.members u) : o=b ∧ p=u :=
  Prod.mk.inj (unique_image ((A.all t).nodup_iff.mpr T.rays_nd)
    (has_iff.mpr h) (has_iff.mpr g) e)

theorem Layout.Has.reader (h : A.Has o p) (t : T.Ready C) :
    T.ok (peek o.members p.1).1 ∧ (peek o.members p.1).1.2=true :=
  (A.valid _ h.1).ok t (peek_mem h.2.1)

theorem Layout.Has.ok (h : A.Has o p) (t : T.Ready C) :
    T.ok (T.pointed o.members p) := (h.reader t).1.pace _ _

theorem Layout.Has.low (h : A.Has (.low l) p) : T.Batch C l := A.valid _ h.1
theorem Layout.Has.high (h : A.Has (.high v j) p) : T.Ride C v j := A.valid _ h.1

theorem Layout.Has.high_zero (h : A.Has (.high v j) p) : p.1=0 ∧ p.2<T.val v.1 := by
  have e : T.Fits [v] p := h.2
  have u : p.1<1 := e.1
  have q : p.1=0 := by omega
  refine ⟨q,?_⟩
  have r := e.2
  rw [q] at r
  exact r

theorem Layout.Has.high_point (h : A.Has (.high v j) p) :
    T.pointed (Parcel.high v j).members p = T.positioned v p.2 := by
  rw [pointed,h.high_zero.1];rfl

def encloses (o : Parcel) (p : Pin) := inside o.members.length p

theorem Layout.Has.partner (h : A.Has o p) (t : T.Ready C) (e : encloses o p) :
    ∃ q, A.Has o q ∧ encloses o q ∧
      T.pointed o.members q = (T.pointed o.members p).rev := by
  cases o with
  | high v j => simp [encloses,Parcel.members,inside,joins,wedges] at e
  | low l =>
    obtain ⟨s,k,u⟩ := any_eq_true.mp e
    obtain ⟨x0,y0,z0⟩ := (h.low.geometry t).1 _ k
    simp only [Bool.or_eq_true,beq_iff_eq] at u
    rcases u with rfl|rfl
    · exact ⟨s.2,⟨h.1,y0⟩,any_eq_true.mpr ⟨_,k,by simp⟩,z0⟩
    · refine ⟨s.1,⟨h.1,x0⟩,any_eq_true.mpr ⟨_,k,by simp⟩,?_⟩
      change T.pointed l _ = (T.pointed l _).rev
      rw [z0,Ray.rev_rev]

theorem Layout.Has.external {b : Parcel} (h : A.Has o p) (g : A.Has b u) (t : T.Ready C)
    (e : T.pointed b.members u = (T.pointed o.members p).rev) (k : encloses o p = false) :
    encloses b u = false := by
  apply Bool.eq_false_iff.mpr
  intro m
  obtain ⟨q,w,f,l⟩ := g.partner t m
  rw [e,Ray.rev_rev] at l
  obtain ⟨rfl,rfl⟩ := w.unique h t l
  rw [k] at f;contradiction

end


end Net
end Crown.Frame
