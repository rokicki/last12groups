import Five.Codes

/-! Enumerate common assignments of the degree flags around each
low center. Use the same flag at all three affected spokes. -/
namespace Crown.Frame.Sight
open List Col
variable {α : Type} {u v : Nat} {c : Col} {s t : Tone}

open Class12 (roll)


def tags (w : Star) : List Bool := if w.isEmpty then signs else [false]

def variants : List Site → List (List Bool)
  | [] => [[]]
  | s::r => (tags s.near).flatMap fun b => (variants r).map (cons b)

def peek [Inhabited α] (l : List α) (j : Nat) := l[j]?.getD default
theorem peek_eq [Inhabited α] {l : List α} {j : Nat} (h : j<l.length) :
    peek l j = l[j] := by simp [peek,getElem?_eq_getElem h]

def Low.tagged (g : Low) (bs : List Bool) (k : Nat) :=
  ((g.fromPos k).sample (peek bs (prevN g.n k)) (peek bs k)
    (peek bs (nextN g.n k))).normal (forward k)

def Low.sequence (g : Low) (bs : List Bool) :=
  (range g.n).map (g.tagged bs)

def Low.sequences (g : Low) :=
  ((variants g.sites).map g.sequence).filter (fun l => l.all Edge.pass)

abbrev Strip := List Int

def numbers (D : Book Key) (l : List Edge) : Strip :=
  l.zipIdx.map fun z => encode D z.1 (forward z.2)
def Low.rows (g : Low) (D : Book Key) := g.sequences.map (numbers D)

end Crown.Frame.Sight

namespace Crown.Frame
open List Col
open Class12 (D Row Rows Paint par par_perm Integral Exact roll roll_perm
  Motion Rotates Rotations on_set injective_on map_extends nodup_cons_parts
  row_sub allperm par_point par_map par_xor par_agree)
variable {F : Frame .C5} {u : F.Names} {P Q : Rows} {r s : Row} {n : Int}

namespace Net
variable {T : Net F} {i j : D}
variable {a b c : Ray}

noncomputable section
open Classical

open Sight
variable {i0 : Col}
variable {sense : Bool} {axis : Col}

variable {k : Nat} {w : List Nat}

variable {i : Col} {h : Bool} {B : Bans}


variable {D : Sight.Book Key}

theorem heavy_in (T : Net F) (dir : Bool) (a : Ray) :
    T.heavyAt a ∈ Sight.tags (T.sitAt dir a).near := by
  simp only [Sight.tags,sitAt,viewEnd,heavyAt]
  split
  next h => simp [show ¬10 ≤ T.val a.rev by omega,signs];split <;> simp
  next h => exact in_signs _

def heavies (T : Net F) (dir : Bool) (a : Ray) :=
  (T.course dir a).map T.heavyAt

theorem assignment (T : Net F) (dir : Bool) (a : Ray) :
    T.heavies dir a ∈ variants (T.actualLow dir a).sites := by
  simp only [heavies,actualLow]
  induction T.course dir a with
  | nil => exact mem_singleton.mpr rfl
  | cons b r ih =>
    rw [map_cons,map_cons,variants]
    exact over_cases (heavy_in _ _ _) (mem_map_of_mem ih)

theorem course_peek {α} [Inhabited α] (ha : T.ok a) (dir : Bool) (f : Ray → α)
    (v : k<T.val a) : peek ((T.course dir a).map f) k = f (T.pace dir a k) := by
  rw [course_walk ha,peek_eq (by simp [v]),getElem_map,walk_get v];rfl

theorem tagged_edge (ha : T.ok a) (e : a.2=true) (u : T.val a ≤ 6)
    (dir : Bool) (v : k<T.val a) :
    (T.actualLow dir a).tagged (T.heavies dir a) k = T.identifier (T.pace dir a k) := by
  rw [Low.tagged,low_n,actual_pos ha,heavies,course_peek ha dir _ (prevN_lt v),
    course_peek ha dir _ v,course_peek ha dir _ (nextN_lt v),pace_prev ha dir v,
    pace_next ha dir v,actual_sample (ha.pace _ _) (by rw [pace_val ha];exact u),
    ← pace_snd e T dir k,common (ha.pace _ _)]

theorem actual_sequence (ha : T.ok a) (e : a.2=true) (u : T.val a ≤ 6) (dir : Bool) :
    (T.actualLow dir a).sequence (T.heavies dir a) = (T.course dir a).map T.identifier := by
  rw [Low.sequence,low_n,← pace_course ha,map_map]
  exact map_inj_left.mpr fun _ h => tagged_edge ha e u dir (mem_range.mp h)

theorem actual_sequences (t : T.Best) (ha : T.ok a) (e : a.2=true)
    (u : T.val a ≤ 6) (dir : Bool) :
    (T.course dir a).map T.identifier ∈ (T.actualLow dir a).sequences := by
  rw [Low.sequences,mem_filter]
  refine ⟨mem_map.mpr ⟨_,assignment T dir a,actual_sequence ha e u dir⟩,?_⟩
  exact test_flat.mpr fun _ h => unblocked (course_mem ha h).1 t

def tickets (T : Net F) (D : Book Key) (dir : Bool) (a : Ray) :=
  (T.course dir a).map (T.ticket D)

theorem actual_numbers (ha : T.ok a) (e : a.2=true) (D : Book Key) (dir : Bool) :
    numbers D ((T.course dir a).map T.identifier) = T.tickets D dir a := by
  rw [numbers,tickets,course_walk ha]
  apply List.ext_getElem
  · simp
  intro j h _
  simp only [length_map,length_zipIdx,walk_length] at h
  rw [getElem_map,getElem_zipIdx,getElem_map,getElem_map,walk_get h]
  simp only [Nat.zero_add,encode,ticket,number]
  rw [← pace_snd e T dir j];rfl

theorem actual_rows (t : T.Best) (ha : T.ok a) (e : a.2=true) (u : T.val a ≤ 6)
    (D : Book Key) (dir : Bool) :
    T.tickets D dir a ∈ (T.actualLow dir a).rows D :=
  mem_map.mpr ⟨_,actual_sequences t ha e u dir,actual_numbers ha e D dir⟩

end


end Net
end Crown.Frame
