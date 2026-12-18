import Class21.Surface

/-!
The only possible two-edge run across a pair of pentagons uses
slots 23 and 34. It cannot extend in either direction.
-/
namespace Class21
open List

def twinSlots (a b : Slot) : Prop :=
  (a=2 ∧ b=9) ∨ (a=9 ∧ b=2) ∨ (a=3 ∧ b=8) ∨ (a=8 ∧ b=3)
instance (a b) : Decidable (twinSlots a b) := by unfold twinSlots; infer_instance

theorem only_twins : ∀ i j a b,
    b ≠ back (succ a) → a ≠ back (succ b) →
    glyph b j = bar (glyph (succ a) i) → glyph a i = bar (glyph (succ b) j) →
    twinSlots a b := by decide +kernel

theorem no_loop : ∀ a i, glyph a i ≠ bar (glyph (succ a) i) := by decide

theorem no_string : ∀ a b c, twinSlots a b → twinSlots (succ a) c → succ c ≠ b := by
  decide +kernel

def pairSlot (s : Slot) : Bool := s=2 || s=3 || s=8 || s=9

abbrev Mode := Fin 3
def suppressed (m : Mode) (s : Slot) : Bool :=
  (m=1 && (s=3 || s=9)) || (m=2 && (s=2 || s=8))

def style (s : Slot) (a b c d e : Bool) : Mode :=
  if (a && suppressed 1 s) || (b && suppressed 1 (succ s)) ||
     (c && suppressed 1 (succ (succ s))) || (d && suppressed 1 (pred (pred s))) ||
     (e && suppressed 1 (pred s)) then 1
  else if a || b || c || d || e then 2 else 0

set_option maxHeartbeats 2000000 in
theorem style_spec : ∀ (s : Slot) (a b c d e : Bool),
    (a → pairSlot s) → (b → pairSlot (succ s)) → (c → pairSlot (succ (succ s))) →
    (d → pairSlot (succ (succ (succ s)))) → (e → pairSlot (succ (succ (succ (succ s))))) →
    (a → !b) → (b → !c) → (c → !d) → (d → !e) → (e → !a) →
    style s a b c d e = style (succ s) b c d e a ∧
    suppressed (style s a b c d e) s = a := by decide +kernel

namespace Surface
variable {A : Type} (r : Surface A)
def U (a : A) := r.O (r.F a)
def R (a : A) := r.G (r.O a)
@[simp] theorem UR (x : A) : r.U (r.R x) = x := by simp [U,R,r.FG,r.OO]
@[simp] theorem RU (x : A) : r.R (r.U x) = x := by simp [U,R,r.OO,r.GF]

theorem no_one (a : A) : r.U a ≠ a := by
  intro h
  have e := r.labels (r.F a)
  unfold U at h
  rw [h,r.move,r.eqK] at e
  exact no_loop _ _ e

noncomputable def small (a : A) : Bool := by
  classical
  exact decide (r.U (r.U a) = a)

theorem small_iff (a : A) : r.small a = true ↔ r.U (r.U a) = a := by
  classical
  simp [small]

theorem small_U (a : A) : r.small (r.U a) = r.small a := by
  apply Bool.eq_iff_iff.mpr
  rw [r.small_iff,r.small_iff]
  exact ⟨fun e => by simpa using congrArg r.R e,congrArg r.U⟩

theorem small_R (a : A) : r.small (r.R a) = r.small a :=
  (r.small_U (r.R a)).symm.trans (by rw [r.UR])

theorem twins (a : A) (h : r.small a) : twinSlots (r.S a) (r.S (r.U a)) := by
  have eq := (r.small_iff _).mp h
  have d (x) : r.S (r.U x) ≠ back (succ (r.S x)) := by
    rw [← r.move]; exact r.diff _
  have t (x) : glyph (r.S (r.U x)) (r.K (r.U x)) =
      bar (glyph (succ (r.S x)) (r.K x)) := by
    rw [← r.move,← r.eqK x]
    exact r.labels _
  have d' := d (r.U a)
  have t' := t (r.U a)
  rw [eq] at d' t'
  exact only_twins _ _ _ _ (d a) d' (t a) t'

theorem allowed_slot (a : A) (h : r.small a) : pairSlot (r.S a) :=
  (by decide : ∀ i j, twinSlots i j → pairSlot i) _ _ (r.twins _ h)

theorem adjacent (a : A) (h : r.small a) : (!r.small (r.F a)) = true := by
  cases e : r.small (r.F a) with
  | false => rfl
  | true =>
    have t := r.twins _ e
    rw [r.move] at t
    have f := congrArg r.O ((r.small_iff _).mp e)
    unfold U at f
    rw [r.OO] at f
    exact (no_string _ _ _ (r.twins _ h) t
      (by rw [← r.move]; exact congrArg r.S f)).elim

noncomputable def mode (a : A) := style (r.S a) (r.small a) (r.small (r.F a))
  (r.small (r.F (r.F a))) (r.small (r.F (r.F (r.F a))))
  (r.small (r.F (r.F (r.F (r.F a)))))

theorem consistent (a : A) :
    r.mode a = r.mode (r.F a) ∧ suppressed (r.mode a) (r.S a) = r.small a := by
  have m (x) := r.allowed_slot x
  have n (x) := r.adjacent x
  have m1 := m (r.F a)
  have m2 := m (r.F (r.F a))
  have m3 := m (r.F (r.F (r.F a)))
  have m4 := m (r.F (r.F (r.F (r.F a))))
  have n4 := n (r.F (r.F (r.F (r.F a))))
  simp only [mode,r.five,r.move] at m1 m2 m3 m4 n4 ⊢
  exact style_spec _ _ _ _ _ _ (m a) m1 m2 m3 m4 (n _) (n _) (n _) (n _) n4

theorem mode_F (a : A) : r.mode (r.F a) = r.mode a := (r.consistent a).1.symm
theorem mode_G (a : A) : r.mode (r.G a) = r.mode a := by
  rw [← r.mode_F (r.G a),r.FG]

theorem move_G (a : A) : r.S (r.G a) = pred (r.S a) := by
  calc
    _ = pred (succ (r.S (r.G a))) := (by decide : ∀ s, s = pred (succ s)) _
    _ = _ := by rw [← r.move,r.FG]

end Surface
end Class21
