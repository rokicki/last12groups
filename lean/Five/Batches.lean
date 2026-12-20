import Five.Fit

/-! Combine the tags on the members of a group. A singleton
has no interior incidences. -/
namespace Crown.Frame.Sight
open List Col
variable {α : Type} {u v : Nat} {c : Col} {s t : Tone}

open Class12 (roll)


def tuples {β : Type} (f : α → List β) : List α → List (List β)
  | [] => [[]]
  | i::q =>
    let tail := tuples f q
    (f i).flatMap fun l => tail.map (cons l)

theorem in_tuples {β γ : Type} {f : α → List β} {l : List γ}
    {g : γ → α} {w : γ → β} (h : ∀ v ∈ l, w v ∈ f (g v)) :
    l.map w ∈ tuples f (l.map g) := by
  induction l with
  | nil => exact mem_singleton.mpr rfl
  | cons a l ih =>
    rw [map_cons,map_cons,tuples]
    rw [forall_mem_cons] at h
    exact over_cases h.1 (mem_map_of_mem (ih h.2))

def valAt (ss : List Strip) (p : Pin) := peek (peek ss p.1) p.2
def synced (ss : List Strip) :=
  (joins ss.length).all fun s => valAt ss s.2 == -valAt ss s.1

def pegs (ss : List Strip) :=
  (range ss.length).flatMap fun i => (range (peek ss i).length).map (Prod.mk i)

def outside (ss : List Strip) := (pegs ss).filter fun p => !(inside ss.length p)
def boundary (ss : List Strip) := (outside ss).map (valAt ss)

structure Bundle where
  q : List Nat
  ss : List Strip
  deriving Inhabited, Repr, DecidableEq

def Registry.assemble (C : Registry) (q : List Nat) :=
  ((tuples (fun i => (C.L.get i).rows C.D) q).filter synced).map (Bundle.mk q)

def Registry.cases (C : Registry) := C.allLow.flatMap C.assemble

@[simp] theorem mem_pegs {ss : List Strip} {p : Pin} :
    p ∈ pegs ss ↔ p.1 < ss.length ∧ p.2 < (peek ss p.1).length := by
  cases p; simp [pegs]

theorem pegs_nd (ss : List Strip) : (pegs ss).Nodup := by
  apply flat_nd nodup_range
  · exact fun _ _ => nd_image nodup_range (fun _ _ _ _ h => (Prod.mk.inj h).2)
  · intro i _ j _ a h k
    obtain ⟨b,_,rfl⟩ := mem_map.mp h
    obtain ⟨c,_,u⟩ := mem_map.mp k
    exact (Prod.mk.inj u).1.symm

end Crown.Frame.Sight

namespace Crown.Frame
open List Col
open Class12 (D Row Rows Paint par par_perm Integral Exact roll roll_perm
  Motion Rotates Rotations on_set injective_on map_extends nodup_cons_parts
  row_sub allperm par_point par_map par_xor par_agree)
variable {r s : Row}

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

variable {p : Pin}

def bundle (T : Net five) (C : Registry) (l : List Reader) :=
  Bundle.mk (T.labelsOf C l) (T.stripsOf C l)

theorem strips_len (T : Net five) (C : Registry) (l : List Reader) :
    (T.stripsOf C l).length = l.length := length_map _

theorem strip_size (T : Net five) (C : Registry) (v : Reader) :
    (T.stripAt C v).length = T.val v.1 := by simp [stripAt,tickets]

theorem fits_iff (T : Net five) (C : Registry) (l : List Reader) (p : Pin) :
    p ∈ pegs (T.stripsOf C l) ↔ T.Fits l p := by
  rw [mem_pegs,strips_len,Fits]
  exact and_congr_right fun e => by rw [stripsOf,peek_map _ e,strip_size]

theorem Fits.ok (h : T.Fits l p) (q : T.Batch C l) (t : T.Ready C) : T.ok (T.pointed l p) :=
  (q.listed t (peek_mem h.1)).ok.pace _ _

theorem Fits.read (h : T.Fits l p) (q : T.Batch C l) (t : T.Ready C) :
    valAt (T.stripsOf C l) p = T.ticket C.D (T.pointed l p) := by
  rw [valAt,stripsOf,peek_map _ h.1,strip_read (q.listed t (peek_mem h.1)).ok _ h.2];rfl

theorem Batch.synced (q : T.Batch C l) (t : T.Ready C) : synced (T.stripsOf C l) := by
  rw [Sight.synced,strips_len]
  apply all_eq_true.mpr
  intro s h
  obtain ⟨f,g,e⟩ := (q.geometry t).1 _ h
  rw [g.read q t,f.read q t,e,ticket_rev];simp

theorem Batch.cases (q : T.Batch C l) (t : T.Ready C) : T.bundle C l ∈ C.cases := by
  apply over_cases (q.mem t)
  exact mem_map_of_mem (mem_filter.mpr
    ⟨in_tuples (fun _ h => (q.listed t h).rows t.best),q.synced t⟩)

end


end Net
end Crown.Frame
