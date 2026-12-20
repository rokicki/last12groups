import Five.Tiles

/-! The location of a spoke in a cyclic reading. -/
namespace Crown.Frame.Sight
open List Col
variable {α : Type} {u v : Nat} {c : Col} {s t : Tone}

open Class12 (roll)


def nextN (n j : Nat) := if j+1<n then j+1 else 0
def prevN (n j : Nat) := if j=0 then n-1 else j-1

theorem nextN_lt {n j : Nat} (v : j<n) : nextN n j < n := by unfold nextN;split <;> omega
theorem prevN_lt {n j : Nat} (v : j<n) : prevN n j < n := by unfold prevN;split <;> omega
theorem nextN_prev {n j : Nat} (v : j<n) : nextN n (prevN n j) = j := by
  unfold nextN prevN;split <;> split <;> omega
theorem prevN_next {n j : Nat} (v : j<n) : prevN n (nextN n j) = j := by
  unfold prevN nextN;split <;> split <;> omega

theorem forward_succ (n : Nat) : forward (n+1) = !forward n := by
  apply Bool.eq_iff_iff.mpr
  simp [forward]
  omega

theorem indices_walk {α : Type} (f : α → α) (a : α) (n : Nat) :
    (range n).map (advance f a) = walk f a n := by
  apply List.ext_getElem
  · simp
  intro i h _
  simp only [length_map,length_range] at h
  rw [getElem_map,getElem_range,walk_get h]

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


def pace (T : Net F) (dir : Bool) (a : Ray) := advance (T.sweep dir) a

theorem ok.pace (ha : T.ok a) (dir : Bool) (k : Nat) : T.ok (T.pace dir a k) := by
  induction k with
  | zero => exact ha
  | succ n ih => exact ih.sweep dir

theorem pace_home (ha : T.ok a) (dir : Bool) (k : Nat) :
    T.home (T.pace dir a k) = T.home a := by
  induction k with
  | zero => rfl
  | succ n ih => exact (sweep_home (ha.pace dir n) dir).trans ih

theorem pace_val (ha : T.ok a) (dir : Bool) (k : Nat) :
    T.val (T.pace dir a k) = T.val a := congrArg deg (pace_home ha dir k)

theorem pace_base (ha : T.ok a) (dir : Bool) (k : Nat) :
    T.base (T.pace dir a k) = T.base a :=
  same_origin (ha.pace dir k) ha (pace_home ha _ _)

theorem pace_snd (e : a.2=true) (T : Net F) (dir : Bool) (k : Nat) :
    (T.pace dir a k).2 = forward k := by
  induction k with
  | zero => exact e
  | succ n ih => rw [forward_succ,← ih];exact sweep_snd _ _ _

theorem pace_end (ha : T.ok a) (dir : Bool) : T.pace dir a (T.val a) = a := by
  have e := (reading (course_closes ha dir)
    ((course_perm _ _ _).symm.subset (ring_here ha))).2
  rwa [course_length] at e

theorem pace_next (ha : T.ok a) (dir : Bool) (v : k < T.val a) :
    T.pace dir a (nextN (T.val a) k) = T.sweep dir (T.pace dir a k) := by
  unfold nextN
  split
  · rfl
  next h =>
    have e := pace_end ha dir
    rw [show T.val a=k+1 by omega] at e
    exact e.symm

theorem pace_prev (ha : T.ok a) (dir : Bool) (v : k < T.val a) :
    T.pace dir a (prevN (T.val a) k) = T.sweep (!dir) (T.pace dir a k) := by
  have e := pace_next ha dir (prevN_lt v)
  rw [nextN_prev v] at e
  exact (sweep_back (ha.pace _ _) dir).symm.trans (congrArg (T.sweep (!dir)) e.symm)

theorem pace_course (ha : T.ok a) (dir : Bool) :
    (range (T.val a)).map (T.pace dir a) = T.course dir a := by
  rw [pace,indices_walk,course_walk ha]

theorem pace_all (ha : T.ok a) (hb : T.ok b) (e : T.home b=T.home a) (dir : Bool) :
    ∃ k < T.val a, T.pace dir a k = b := by
  have k := (course_perm T dir a).symm.subset (ha.read.1.symm.subset (from_home hb e))
  rw [course_walk ha] at k
  exact walk_in.mp k

theorem pace_unique {j k : Nat} (ha : T.ok a) (u : j < T.val a) (v : k < T.val a)
    (e : T.pace sense a j = T.pace sense a k) : j=k := by
  have n := (course_perm T sense a).symm.nodup ha.nd
  rw [course_walk ha] at n
  exact walk_unique n u v e

theorem actual_pos (ha : T.ok a) (dir : Bool) (k : Nat) :
    (T.actualLow dir a).fromPos k = T.actualLow dir (T.pace dir a k) := by
  induction k with
  | zero => rfl
  | succ n ih =>
    change ((T.actualLow dir a).fromPos n).shift = _
    rw [ih,actual_shift (ha.pace dir n)];rfl

end


end Net
end Crown.Frame
