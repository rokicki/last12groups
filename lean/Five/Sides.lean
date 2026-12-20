import Five.Pins

/-! Name the two incident faces of an edge by comparing their
tones in the coordinates of the positive end. -/
namespace Crown.Frame.Sight
open List Col
variable {α : Type} {u v : Nat} {c : Col} {s t : Tone}

open Class12 (roll)

variable {P : Fees} {C : Registry} {S : Stock} {b : Bundle} {p : Pin} {G : Graph} {e : Line}


def Registry.smaller (C : Registry) (p : Pin) :=
  let w := (C.rose p).center
  let shift := fun t => if forward p.2 then t else dye .y t
  decide (order (shift (Star.now w)) < order (shift (Star.was w)))

def Registry.pick (C : Registry) (p : Pin) (f : Bool) :=
  C.neighbor p (C.smaller p == f)

def Registry.nextBit (C : Registry) (p : Pin) (f : Bool) :=
  let v := C.smaller (C.pick p f)
  if C.smaller p == f then !v else v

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


variable {S : Stock} {P : Fees} {f : Bool} {x : Clip}

def frontBit (T : Net five) (dir : Bool) (a : Ray) :=
  let orderAt := fun b => Sight.order (dye (inv (T.base (oriented a))) (T.viewTone dir b))
  decide (orderAt a < orderAt a.rev)

theorem bit_rev (T : Net five) (dir : Bool) (a : Ray) :
    T.frontBit (!dir) a.rev = T.frontBit dir a := by
  simp only [frontBit,oriented_rev,Ray.rev_rev,viewTone_rev,Bool.not_not]

theorem bit_flip (ha : T.ok a) (dir : Bool) :
    T.frontBit (!dir) a = !T.frontBit dir a := by
  have v := mt order_inj (view_ne ha (T.base (oriented a)) dir)
  apply Bool.eq_iff_iff.mpr
  simp only [frontBit,viewTone_rev,Bool.not_not,decide_eq_true_eq,Bool.not_eq_true',
    decide_eq_false_iff_not] at *
  omega

theorem bit_tone (T : Net five) (a : Ray) (g : Tone) :
    (if a.2 then dye (inv (T.base a)) g else dye .y (dye (inv (T.base a)) g)) =
      dye (inv (T.base (oriented a))) g := by
  unfold oriented
  split
  · rfl
  next e =>
    have v : T.base a = Sight.rot (T.base a.rev) Col.y := by
      rw [across,ite_eq_right e];exact (succ_pred _).symm
    rw [v,dye_shift]

theorem OnPin.smaller (y : T.OnPin C a p sense) :
    C.smaller p = T.frontBit sense a := by
  simp only [Registry.smaller,y.rose.1,view_now y.ok,view_was y.ok,y.dir,bit_tone]
  rfl

theorem OnPin.move (y : T.OnPin C a p sense) (d : Bool) :
    T.OnPin C (T.sweep d a) (C.pick p (T.frontBit d a)) sense ∧
    C.nextBit p (T.frontBit d a) = T.frontBit (!d) (T.sweep d a) := by
  have v : (C.smaller p == T.frontBit d a) = (d==sense) := by
    rw [y.smaller]
    rcases (by decide : ∀ a b : Bool, a=b ∨ a=(!b)) d sense with rfl|rfl
    · simp
    · rw [bit_flip y.ok];cases T.frontBit sense a <;> cases sense <;> decide
  have t : T.OnPin C (T.sweep d a) (C.pick p (T.frontBit d a)) sense := by
    rw [Registry.pick,v]
    have b := y.more (d==sense)
    rw [show (if (d==sense) then sense else !sense)=d by cases d <;> cases sense <;> decide] at b
    exact b
  refine ⟨t,?_⟩
  rw [Registry.nextBit,v,t.smaller]
  rcases (by decide : ∀ a b : Bool, a=b ∨ a=(!b)) d sense with rfl|rfl
  · rw [beq_self_eq_true,ite_eq_left rfl,bit_flip (y.ok.sweep d)]
  · rw [Bool.not_not,ite_eq_right (by cases sense <;> decide : ((!sense) == sense) ≠ true)]

end


end Net
end Crown.Frame
