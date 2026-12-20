import Five.Window
import Crown.Truncate
/-! Enumerate actual words with the specified tones. Each candidate
also has to reproduce the original directed marked star. -/
namespace Crown.Frame.Sight
open List Col
variable {α : Type} {u v : Nat} {c : Col} {s t : Tone}

open Class12 (roll)

def options (p : Dot) :=
  if p.tone.first = p.tone.last then [p.tone.first] else [p.tone.first,p.tone.last]

def words : Star → List (List Ink)
  | [] => [[]]
  | p::w => (options p).flatMap fun l => (words w).map (cons l)

def annotate (i : Col) (h : Bool) (prev : Ink) : Star → List Ink → Clues
  | p::w,l::t => ⟨h,nextCol h i,p.mark,l,prev⟩ :: annotate i (!h) l w t
  | _,_ => []

def readings (i : Col) (h : Bool) (w : Star) :=
  ((words w).map (fun L => annotate i h (L.getLastD .o) w L)).filter
    (fun p => Clues.direct i h p && Clues.draw i p == w)

theorem chosen {t : Dot} {l : Ink} (h : t.tone.has l) : l ∈ options t := by
  simp only [Tone.has,Bool.or_eq_true,beq_iff_eq] at h
  unfold options
  split <;> simp <;> grind
end Crown.Frame.Sight

namespace Crown.Frame
open List Col
open Class12 (D Row Rows Paint par par_perm Integral Exact roll roll_perm
  Motion Rotates Rotations on_set injective_on map_extends nodup_cons_parts
  row_sub allperm par_point par_map par_xor par_agree)
variable {d : Job} {F : Frame d} {u : F.Names} {P Q : Rows} {r s : Row} {n : Int}

namespace Net
variable {T : Net F} {i j : D}
variable {a b c : Ray}

noncomputable section
open Classical

open Sight
variable {i0 : Col}
variable {sense : Bool} {axis : Col}

theorem ink_word (ha : T.ok a) : (T.ring a).map T.ink ∈ words (T.star a) := by
  have t : ∀ p ∈ T.ring a, T.ink p ∈ options (T.dot p) :=
    fun p h => chosen (offer_has_self (on_ring ha h).1)
  unfold star
  generalize T.ring a = L at *
  induction L with
  | nil => simp [words]
  | cons p L ih =>
    rw [forall_mem_cons] at t
    rw [map_cons,map_cons,words]
    exact over_cases t.1 (mem_map_of_mem (ih t.2))

theorem ink_end (ha : T.ok a) :
    ((T.ring a).map T.ink).getLastD .o = T.ink a.rev := by
  have m : (T.ring a).map (fun b => T.ink b.rev) = unroll ((T.ring a).map T.ink) := by
    rw [unroll_map,← ring_prev_map ha,map_map]
    exact map_inj_left.mpr fun b h => (prev_ink (on_ring ha h).1).symm
  have g : ∀ p : List Ink, (unroll p).headD .o = p.getLastD .o := by
    intro p
    obtain ⟨q,rfl⟩ := (show ∃ q : List Ink, p=q.reverse from ⟨_,(reverse_reverse p).symm⟩)
    cases q <;> simp [unroll,roll]
  rw [← g,← m]
  obtain ⟨l,t⟩ := course_start ha true
  change T.ring a = a::l at t
  rw [t];rfl

theorem marked_walk (ha : T.ok a) (n : Nat) :
    annotate (T.base a) a.2 (T.ink a.rev) ((walk T.spin a n).map T.dot)
      ((walk T.spin a n).map T.ink) = (walk T.spin a n).map T.clue := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [walk,map_cons,map_cons,map_cons,annotate]
    rw [← ih ha.spin,spin_base ha,spin_snd,across_ink ha,clue,across]
    rfl

theorem clue_mem (ha : T.ok a) :
    T.clues a ∈ readings (T.base a) a.2 (T.star a) := by
  apply mem_filter.mpr
  refine ⟨mem_map.mpr ⟨_,ink_word ha,?_⟩,
    (Bool.and_eq_true _ _).mpr ⟨direct_clues ha,beq_iff_eq.mpr (draw_star ha)⟩⟩
  rw [ink_end ha];exact marked_walk ha _

theorem every_reading {p : Clues} (ha : T.ok a)
    (h : p ∈ readings (T.base a) a.2 (T.star a)) :
    ∃ S : Pick T, S.recolor.clues a = p := by
  have e := (Bool.and_eq_true _ _).mp (mem_filter.mp h).2
  exact ha.spell e.1 (beq_iff_eq.mp e.2)

end


end Net
end Crown.Frame
