import Five.Registry

/-! Untagged signed indices at low records. -/
namespace Crown.Frame.Sight
open List Col
variable {α : Type} {u v : Nat} {c : Col} {s t : Tone}

open Class12 (roll)


abbrev Pin := Nat × Nat

namespace Registry
def raw (C : Registry) (i t : Nat) := signed (forward t) (C.D.ix ((C.L.get i).keyAt t) : Int)
def signedAt (C : Registry) (p : Pin) := C.raw p.1 p.2
def rose (C : Registry) (p : Pin) := ((C.L.get p.1).fromPos p.2).rose
def rings (C : Registry) (q : List Nat) := q.map C.L.get
def every (C : Registry) (i : Nat) := (range (C.L.get i).n).map (Prod.mk i)
def pins (C : Registry) := C.live.flatMap C.every
end Registry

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


def naked (T : Net five) (C : Registry) (a : Ray) :=
  signed a.2 (C.D.ix (T.identifier a).key : Int)

@[simp] theorem naked_rev (T : Net five) (C : Registry) (a : Ray) :
    T.naked C a.rev = -T.naked C a := by rw [naked,id_rev,Ray.rev_snd,Sight.opposite,naked]

theorem naked_mag (T : Net five) (C : Registry) (a : Ray) :
    (T.naked C a).natAbs = T.number C.D a / 16 := by
  rw [naked,magnitude,number,mainIndex]

theorem raw_ne (p : T.Ready C) (ha : T.ok a) : T.naked C a ≠ 0 := by
  intro e
  have h := p.coded.range ha
  have q := naked_mag T C a
  rw [e] at q;omega

namespace Listed
variable (p : T.Listed C v)
include p

theorem center : (C.L.get (T.labelAt C v)).core = T.viewStar (T.base v.1) v.2 v.1 := by
  rw [p.entry];rfl
theorem len : (C.L.get (T.labelAt C v)).n = T.val v.1 := by rw [p.entry];exact low_n _ _ _
theorem role : (C.L.get (T.labelAt C v)).kind = T.role v.2 v.1 := by rw [p.entry];rfl

theorem raw (k : Nat) : C.raw (T.labelAt C v) k = T.naked C (T.positioned v k) := by
  rw [Registry.raw,p.entry,readAt,actual_key p.ok p.pos p.low,← pace_snd p.pos T v.2 k];rfl

theorem pin (h : k < T.val v.1) : (T.labelAt C v,k) ∈ C.pins :=
  over_cases p.live (mem_map_of_mem (mem_range.mpr (by rw [p.len]; exact h)))

theorem rose (k : Nat) :
    T.Admits (T.base (T.positioned v k)) v.2 (T.positioned v k)
      (C.rose (T.labelAt C v,k)) := by
  simp only [Registry.rose,p.entry,readAt,actual_pos p.ok]
  exact actual_rose (p.ok.pace _ _) _

theorem rows (t : T.Best) :
    T.stripAt C v ∈ (C.L.get (T.labelAt C v)).rows C.D := by
  rw [p.entry]; exact actual_rows t p.ok p.pos p.low C.D v.2

end Listed

def labelsOf (T : Net five) (C : Registry) (l : List Reader) := l.map (T.labelAt C)
def stripsOf (T : Net five) (C : Registry) (l : List Reader) := l.map (T.stripAt C)

theorem rings_labels (p : ∀ v ∈ l, T.Listed C v) :
    C.rings (T.labelsOf C l) = l.map T.readAt := by
  rw [Registry.rings,labelsOf,map_map]
  exact map_inj_left.mpr fun v h => (p v h).entry

theorem strip_read (ha : T.ok v.1) (C : Registry) (h : k<T.val v.1) :
    peek (T.stripAt C v) k = T.ticket C.D (T.positioned v k) := course_peek ha _ _ h

end


end Net
end Crown.Frame
