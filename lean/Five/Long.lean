import Five.Direction

/-! States shared between successive spokes at large degrees. The
two optional tones look past a neighboring four to its outside. -/
namespace Crown.Frame.Sight
open List Col
variable {α : Type} {u v : Nat} {c : Col} {s t : Tone}

open Class12 (roll)


def farNode (h : Bool) (l u : Wing) (p : Tone) (e f : Option Tone) :=
  (hash (h,l,u,p,e,f)).toNat % 2^60

def byFour (r : Wing) (p : Tone) := if r.four then some p else none

def farLine (g : Edge) (h : Bool) (w : Int) : Line :=
  ⟨farNode h g.l g.b g.p g.e (byFour g.l g.q),
   farNode (!h) g.b g.r g.q (byFour g.r g.p) g.f,
   0,w,⟨h,g.q,g.b.star⟩⟩

def farRows (D : Book Key) (n : Nat) : List Line :=
  if (decode D n).legal && decide (16 ≤ n) then
    signs.flatMap fun h => signs.flatMap fun f =>
      let w := frontEdge D n h f
      if w.a.high && w.a.heavy then [farLine w h (signed h (n:Int))] else []
  else []

def distant (C : Registry) := (range (16*C.D.cells.size)).flatMap (farRows C.D)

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


def distantAt (T : Net five) (C : Registry) (a : Ray) :=
  farLine (T.edgeView (T.base a) true a) a.2 (T.ticket C.D a)

theorem distant_in (t : T.Ready C) (ha : T.ok a) (u : 12 ≤ T.val a) :
    T.distantAt C a ∈ distant C := by
  obtain ⟨m,n⟩ := t.coded.range ha
  apply over_cases (mem_range.mpr n)
  rw [farRows,t.coded.decode ha,id_legal ha t.best,decide_eq_true m,Bool.and_self,ite_eq_left rfl]
  obtain ⟨f,e⟩ := front_actual t ha true
  apply over_cases (in_signs a.2)
  apply over_cases (in_signs f)
  have w : (T.edgeView (T.base a) true a).a.high && (T.edgeView (T.base a) true a).a.heavy := by
    simp only [edgeView,viewEnd_high ha,decide_eq_true (show 8 ≤ T.val a by omega),Bool.true_and]
    exact decide_eq_true (show 10 ≤ T.val a by omega)
  simp only [e,w,↓reduceIte];exact mem_cons_self

theorem previous_shade (ha : T.ok a) (v : 8 ≤ T.val a) (axis : Col) (dir : Bool) :
    T.shade axis (!dir) (T.sweep dir a) =
      byFour (T.afterEnd axis dir a) (dye (inv axis) (T.viewTone dir a.rev)) := by
  simp only [shade,sweep_val ha,afterEnd,byFour,viewEnd_four,beq_iff_eq,
    show T.val a ≠ 4 by omega,false_and,↓reduceIte,v,and_true,Bool.not_not]
  rw [viewTone_rev]
  have q := opposite_outer (ha.sweep dir) (!dir)
  rw [Bool.not_not,sweep_back ha] at q
  rw [q]

theorem next_shade (ha : T.ok a) (v : 8 ≤ T.val a) (axis : Col) (dir : Bool) :
    byFour (T.beforeEnd axis dir (T.sweep dir a))
      (dye (inv axis) (T.viewTone dir (T.sweep dir a))) =
      T.shade axis dir a := by
  simp only [beforeEnd,sweep_back ha,shade,byFour,viewEnd_four,beq_iff_eq,
    show T.val a ≠ 4 by omega,false_and,↓reduceIte,v,and_true,opposite_outer ha]

theorem far_fit (ha : T.ok a) (v : 8 ≤ T.val a) (dir : Bool) (i : Col) (m n : Int) :
    (farLine (T.edgeView i dir a) a.2 m).dst =
      (farLine (T.edgeView i dir (T.sweep dir a)) (T.sweep dir a).2 n).src := by
  have h := next_shade ha v i dir
  rw [beforeEnd,sweep_back ha] at h
  simp only [farLine,edgeView,sweep_snd,sweep_back ha,viewTone_sweep ha,h,
    previous_shade ha v,afterEnd]

theorem distant_fit (ha : T.ok a) (C : Registry) (v : 12 ≤ T.val a) :
    (T.distantAt C a).dst = (T.distantAt C (T.spin a)).src := by
  rw [distantAt,distantAt,spin_base ha]
  exact far_fit ha (by omega) true _ _ _

end


end Net
end Crown.Frame
