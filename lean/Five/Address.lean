import Five.Support
import Five.FaceCost

/-! Reindex the partition by corners as well as spokes. For a
corner take its first spoke in the spin order of the sphere. -/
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

def turnRay (T : Net five) (dir : Bool) (a : Ray) := if dir then T.prev a else a

def spot (T : Net five) (f : Bool) (l : List Reader) (p : Pin) :=
  if f then T.turnRay (peek l p.1).2 (T.pointed l p) else T.pointed l p

def locate (T : Net five) (f : Bool) (x : Clip) := T.spot f x.1.members x.2

def cornersOf (T : Net five) (v : Reader) :=
  ((range (T.val v.1)).map (T.positioned v)).map (T.turnRay v.2)

theorem corner_image (T : Net five) (l : List Reader) :
    (T.positions l).map (T.spot true l) = l.flatMap T.cornersOf := by
  have q := congrArg (List.flatMap T.cornersOf) (indices_peek l)
  rw [flatMap_map] at q
  rw [positions,map_flatMap,← q]
  simp only [cornersOf,map_map,Function.comp_def,spot,pointed,↓reduceIte]

theorem corner_perm (h : T.ok v.1) :
    (T.cornersOf v).Perm (T.fan (T.home v.1)) := by
  unfold cornersOf positioned
  rw [pace_course h]
  apply Perm.trans _ h.read.1
  apply Perm.trans ((course_perm T v.2 v.1).map _)
  cases v.2
  · change ((T.ring v.1).map id).Perm _
    rw [map_id]
  · change ((T.ring v.1).map T.prev).Perm _
    rw [ring_prev_map h];exact unroll_perm _

theorem Layout.locates (A : Layout T C) (t : T.Ready C) (f : Bool) :
    (A.clips.map (T.locate f)).Perm T.rays := by
  cases f
  · exact A.all t
  have y := A.covers.flatMap_right T.fan
  rw [flatMap_assoc] at y
  rw [clips,map_flatMap]
  refine Perm.trans (l₂:=A.parts.flatMap (fun o => (T.owned o).flatMap T.fan)) ?_ ?_
  · apply perm_chunks
    intro o h
    rw [marksAt,map_map]
    change ((T.positions o.members).map (T.spot true o.members)).Perm _
    rw [corner_image,owned,flatMap_map]
    exact perm_chunks (fun _ e => corner_perm ((A.valid o h).ok t e).1)
  · rw [flatMap_def (l:=T.Z)] at y
    exact y.trans T.all_fans

theorem Layout.exists_at (A : Layout T C) (t : T.Ready C) (f : Bool) (ha : T.ok a) :
    ∃ x ∈ A.clips, T.locate f x = a :=
  mem_map.mp ((A.locates t f).symm.subset (in_rays.mpr ha))

def Layout.lookup (A : Layout T C) (f : Bool) (a : Ray) :=
  if h : ∃ x ∈ A.clips, T.locate f x=a then h.choose else default

theorem Layout.address (A : Layout T C) (t : T.Ready C) (f : Bool) (ha : T.ok a) :
    A.lookup f a ∈ A.clips ∧ T.locate f (A.lookup f a) = a := by
  have h := A.exists_at t f ha
  rw [lookup,dite_eq_left h];exact h.choose_spec

theorem Layout.at_loc (A : Layout T C) (t : T.Ready C) (f : Bool) (h : x ∈ A.clips) :
    A.lookup f (T.locate f x) = x := by
  have z : T.ok (T.locate f x) :=
    in_rays.mp ((A.locates t f).subset (mem_map_of_mem h))
  obtain ⟨m,e⟩ := A.address t f z
  exact unique_image ((A.locates t f).nodup_iff.mpr T.rays_nd) m h e

theorem Layout.Has.lookup (h : A.Has o p) (t : T.Ready C) (f : Bool) :
    A.lookup f (T.spot f o.members p) = (o,p) :=
  A.at_loc t f (has_iff.mpr h)

theorem Layout.point (A : Layout T C) (t : T.Ready C) (f : Bool) (ha : T.ok a) :
    ∃ o p, A.Has o p ∧ T.spot f o.members p=a := by
  obtain ⟨⟨o,p⟩,k,e⟩ := A.exists_at t f ha
  exact ⟨_,_,has_iff.mp k,e⟩

end


end Net
end Crown.Frame
