import Five.Parcels

/-! Positions in the partition list every directed ray exactly once. -/
namespace Crown.Frame.Sight
open List Col
variable {α : Type} {u v : Nat} {c : Col} {s t : Tone}

open Class12 (roll)


theorem perm_chunks {β : Type} {l : List α} {f g : α → List β}
    (h : ∀ a ∈ l, (f a).Perm (g a)) : (l.flatMap f).Perm (l.flatMap g) := by
  induction l with
  | nil => exact .nil
  | cons a l ih =>
    rw [forall_mem_cons] at h
    rw [flatMap_cons,flatMap_cons]
    exact h.1.append (ih h.2)

theorem indices_peek [Inhabited α] (l : List α) :
    (range l.length).map (peek l) = l := by
  apply List.ext_getElem
  · simp
  intro i _ h
  rw [getElem_map,getElem_range,peek_eq h]

theorem unique_image {β : Type} {l : List α} {f : α → β}
    (nd : (l.map f).Nodup) {a b : α} (p : a ∈ l) (q : b ∈ l) (e : f a=f b) : a=b := by
  obtain ⟨i,h,rfl⟩ := mem_iff_getElem.mp p
  obtain ⟨j,k,rfl⟩ := mem_iff_getElem.mp q
  have s : i=j := (nd.getElem_inj (i:=i) (j:=j) (hi:=by simp [h]) (hj:=by simp [k])).mp
    (by rw [getElem_map,getElem_map];exact e)
  subst j;rfl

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


def positions (T : Net five) (l : List Reader) :=
  (range l.length).flatMap (fun j => (range (T.val (peek l j).1)).map (Prod.mk j))

theorem pos_iff : p ∈ T.positions l ↔ T.Fits l p := by
  cases p; simp [positions,Fits]

theorem pos_ident (T : Net five) (C : Registry) (l : List Reader) :
    pegs (T.stripsOf C l) = T.positions l := by
  rw [pegs,strips_len,positions,flatMap_def,flatMap_def]
  congr 1
  exact map_inj_left.mpr fun i h => by rw [stripsOf,peek_map _ (mem_range.mp h),strip_size]

theorem pos_image (T : Net five) (l : List Reader) :
    (T.positions l).map (T.pointed l) =
      l.flatMap (fun v => (range (T.val v.1)).map (T.positioned v)) := by
  have q := congrArg (List.flatMap (fun v : Reader =>
    (range (T.val v.1)).map (T.positioned v))) (indices_peek l)
  rw [flatMap_map] at q
  rw [positions,map_flatMap,← q]
  simp only [map_map,Function.comp_def,pointed]

theorem ValidPart.ok (p : T.ValidPart C o) (t : T.Ready C) (h : v ∈ o.members) :
    T.ok v.1 ∧ v.1.2=true := by
  cases o with
  | low l =>
    have x0 := Batch.listed p t h
    exact ⟨x0.ok,x0.pos⟩
  | high r j =>
    have hx : T.Ride C r j := p
    rw [show v=r from mem_singleton.mp h]
    exact ⟨hx.ok,hx.pos⟩

theorem ValidPart.fans (p : T.ValidPart C o) (t : T.Ready C) :
    ((T.positions o.members).map (T.pointed o.members)).Perm
      ((T.owned o).flatMap T.fan) := by
  rw [pos_image,owned,flatMap_map]
  apply perm_chunks
  intro v h
  have g := (p.ok t h).1
  change ((range (T.val v.1)).map (T.pace v.2 v.1)).Perm _
  rw [pace_course g]
  exact (course_perm T v.2 v.1).trans g.read.1

abbrev Clip := Parcel × Pin
def marksAt (T : Net five) (o : Parcel) := (T.positions o.members).map (Prod.mk o)
def markedRay (T : Net five) (x0 : Clip) := T.pointed x0.1.members x0.2
def Layout.clips (A : Layout T C) := A.parts.flatMap T.marksAt

theorem Layout.all (A : Layout T C) (t : T.Ready C) :
    (A.clips.map T.markedRay).Perm T.rays := by
  have y := A.covers.flatMap_right T.fan
  rw [flatMap_assoc] at y
  rw [clips,map_flatMap]
  refine Perm.trans (l₂:=A.parts.flatMap (fun o => (T.owned o).flatMap T.fan)) ?_ ?_
  · apply perm_chunks
    intro o h
    rw [marksAt,map_map]
    exact (A.valid o h).fans t
  · rw [flatMap_def (l:=T.Z)] at y
    exact y.trans T.all_fans

end


end Net
end Crown.Frame
