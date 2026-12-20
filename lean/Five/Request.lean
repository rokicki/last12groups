import Five.RimTest
import Five.EdgeSum

/-! Endpoints of a designated rim pair. One comes from a six,
the other from a four. This distinguishes the two reversed spokes
at the target corner even if a vertex occurs several times. -/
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

abbrev Demand := List Reader × Coupling
variable {z : Demand} {x₀ y₀ : Ray}

def recipients (T : Net five) (x y : Ray) :=
  if T.spin x.rev=y.rev then x.rev else y.rev

def receive (T : Net five) (z : Demand) :=
  T.recipients (T.pointed z.1 z.2.1) (T.pointed z.1 z.2.2)

def Parcel.debits : Parcel → List Demand
  | .low l => (rims l.length).map (Prod.mk l)
  | .high _ _ => []

def Layout.debits (A : Layout T C) := A.parts.flatMap Parcel.debits

def Layout.Owes (A : Layout T C) (z : Demand) :=
  Parcel.low z.1 ∈ A.parts ∧ z.2 ∈ rims z.1.length

theorem owes_iff : z ∈ A.debits ↔ A.Owes z := by
  cases z with
  | mk l s =>
    rw [Layout.debits,mem_flatMap]
    constructor
    · rintro ⟨o,e,f⟩
      cases o with
      | low t =>
        obtain ⟨_,h,q⟩ := mem_map.mp f
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj q
        exact ⟨e,h⟩
      | high => contradiction
    · exact fun h => ⟨_,h.1,mem_map_of_mem h.2⟩

namespace Layout.Owes
variable (g : A.Owes z)
include g

theorem batch : T.Batch C z.1 := A.valid _ g.1

theorem ends (t : T.Ready C) : T.EndsAt z.1 z.2 := (g.batch.geometry t).2 _ g.2

theorem first (t : T.Ready C) : A.Has (.low z.1) z.2.1 := ⟨g.1,(g.ends t).1⟩

theorem sides (t : T.Ready C) :
    ((T.pointed z.1 z.2.1).rev = T.receive z ∧
     (T.pointed z.1 z.2.2).rev = T.spin (T.receive z)) ∨
    ((T.pointed z.1 z.2.2).rev = T.receive z ∧
     (T.pointed z.1 z.2.1).rev = T.spin (T.receive z)) := by
  obtain ⟨_,_,_,_,e⟩ := g.ends t
  unfold receive recipients
  split
  next h => exact .inl ⟨rfl,h.symm⟩
  next h => exact .inr ⟨rfl,(e.resolve_left h).symm⟩

theorem ok (t : T.Ready C) : T.ok (T.receive z) := by
  obtain ⟨p,q,_⟩ := g.ends t
  unfold receive recipients
  split
  · exact (p.ok g.batch t).rev
  · exact (q.ok g.batch t).rev

theorem knot (t : T.Ready C) :
    (T.bundle C z.1).rimAt z.2 = T.elbow C (T.receive z) := by
  obtain ⟨p,q,_⟩ := g.ends t
  rw [Bundle.rimAt,p.code g.batch t,q.code g.batch t,← ticket_rev,← ticket_rev]
  rcases g.sides t with ⟨a,b⟩|⟨a,b⟩
  · rw [a,b];rfl
  · rw [a,b];exact knot_flip t (g.ok t) (g.ok t).spin rfl

theorem eq_first (t : T.Ready C) :
    T.pointed z.1 z.2.1 = if T.val (T.receive z).rev=6 then (T.receive z).rev
      else (T.spin (T.receive z)).rev := by
  obtain ⟨_,_,f,b,_⟩ := g.ends t
  rcases g.sides t with ⟨a,_⟩|⟨a,c⟩
  · rw [← a,Ray.rev_rev,ite_eq_left f]
  · rw [← c,← a,Ray.rev_rev,Ray.rev_rev,ite_eq_right (by omega : T.val (T.pointed z.1 z.2.2)≠6)]

theorem unique {y : Demand} (t : T.Ready C) (h : A.Owes y)
    (e : T.receive z=T.receive y) : z=y := by
  have u : T.pointed z.1 z.2.1 = T.pointed y.1 y.2.1 := by
    rw [g.eq_first t,h.eq_first t,e]
  obtain ⟨l,k⟩ := (g.first t).unique (h.first t) t u
  have b : z.1=y.1 := Parcel.low.inj l
  apply Prod.ext b
  have r := h.2
  rw [← b] at r
  exact unique_image g.batch.rim_nd g.2 r k

end Layout.Owes

end


end Net
end Crown.Frame
