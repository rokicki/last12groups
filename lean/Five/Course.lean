import Five.Look
import Crown.Previous

/-! Read the cycle in either sense, still starting at the same spoke. -/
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

def sweep (T : Net F) (sense : Bool) := if sense then T.spin else T.prev

theorem ok.sweep (ha : T.ok a) (dir : Bool) : T.ok (T.sweep dir a) := by
  cases dir;exact ha.prev;exact ha.spin

theorem sweep_base (ha : T.ok a) (dir : Bool) : T.base (T.sweep dir a) = T.base a := by
  cases dir;exact prev_base ha;exact spin_base ha

theorem sweep_home (ha : T.ok a) (dir : Bool) : T.home (T.sweep dir a) = T.home a := by
  cases dir;exact prev_home ha;exact spin_home ha

theorem sweep_val (ha : T.ok a) (dir : Bool) : T.val (T.sweep dir a) = T.val a :=
  congrArg deg (sweep_home ha dir)

@[simp] theorem sweep_snd (T : Net F) (dir : Bool) (a : Ray) :
    (T.sweep dir a).2 = !a.2 := by cases dir;exact prev_snd _ _; rfl

theorem sweep_back (ha : T.ok a) (dir : Bool) : T.sweep (!dir) (T.sweep dir a) = a := by
  cases dir;exact spin_prev ha;exact prev_spin ha

def course (T : Net F) (sense : Bool) (a : Ray) :=
  if sense then T.ring a else unroll (T.ring a).reverse

@[simp] theorem course_length (T : Net F) (sense : Bool) (a : Ray) :
    (T.course sense a).length = T.val a := by cases sense <;> simp [course]

theorem course_perm (T : Net F) (sense : Bool) (a : Ray) :
    (T.course sense a).Perm (T.ring a) := by
  cases sense
  · exact (unroll_perm _).trans (reverse_perm _)
  · exact Perm.refl _

theorem course_mem (ha : T.ok a) (k : b ∈ T.course sense a) : T.ok b ∧ T.home b = T.home a :=
  on_ring ha ((course_perm _ _ _).subset k)

theorem rev_unroll {α} (l : List α) : (unroll l).reverse = roll l.reverse := by
  simp [unroll]

theorem course_sweep (ha : T.ok a) (dir : Bool) :
    T.course dir (T.sweep dir a) = roll (T.course dir a) := by
  cases dir
  · change unroll (T.ring (T.prev a)).reverse = roll (unroll (T.ring a).reverse)
    rw [prev_ring ha,rev_roll,rev_unroll,roll_rev]
  · exact spin_ring ha

theorem ring_prev_map (ha : T.ok a) :
    (T.ring a).map T.prev = unroll (T.ring a) := by
  have e : ((T.ring a).map T.spin).map T.prev = T.ring a := by
    rw [map_map]
    exact ((map_inj_left (g:=id)).mpr (fun _ h => prev_spin (on_ring ha h).1)).trans (map_id _)
  rw [closes ha,← Class12.roll_map] at e
  exact (roll_rev _).symm.trans (congrArg unroll e)

theorem course_closes (ha : T.ok a) (dir : Bool) :
    (T.course dir a).map (T.sweep dir) = roll (T.course dir a) := by
  cases dir
  · change (unroll (T.ring a).reverse).map T.prev = roll (unroll (T.ring a).reverse)
    rw [← unroll_map,map_reverse,ring_prev_map ha,rev_roll,rev_unroll,roll_rev]
  · exact closes ha

theorem course_start (ha : T.ok a) (dir : Bool) : ∃ L, T.course dir a = a::L := by
  have h := ha.size
  unfold course ring
  cases e : T.val a with
  | zero => omega
  | succ n =>
    cases dir <;> simp [walk,unroll,roll]

theorem course_walk (ha : T.ok a) (dir : Bool) :
    T.course dir a = walk (T.sweep dir) a (T.val a) := by
  obtain ⟨L,k⟩ := course_start ha dir
  have v := course_closes ha dir
  have l := T.course_length dir a
  rw [k] at v l
  rw [k,← l,length_cons]
  exact (follow v).1.symm

theorem course_head {α : Type} [Inhabited α] (ha : T.ok a) (sense) (f : Ray → α) :
    head ((T.course sense a).map f) = f a := by
  obtain ⟨L,k⟩ := course_start ha sense
  rw [k];rfl

end


end Net
end Crown.Frame
