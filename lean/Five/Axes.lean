import Crown.Palette

/-! Relative color coordinates. Axis i sends the first local color
to the actual color i. It preserves the zero label. -/
namespace Crown.Frame.Sight
open List Col
variable {α : Type} {u v : Nat} {c : Col} {s t : Tone}

def rot (i : Col) : Col → Col
  | .x => i
  | .y => succ i
  | .z => pred i

def inv : Col → Col
  | .x => .x
  | .y => .z
  | .z => .y

def hue (i : Col) : Ink → Ink
  | .o => .o
  | .i => match i with
    | .x => .i | .y => .j | .z => .k
  | .j => match i with
    | .x => .j | .y => .k | .z => .i
  | .k => match i with
    | .x => .k | .y => .i | .z => .j

def dye (i : Col) : Tone → Tone
  | .one r => .one (hue i r)
  | .two r s => twin (hue i r) (hue i s)

@[simp] theorem rot_x (c : Col) : rot .x c = c := by cases c <;> rfl
@[simp] theorem rot_self (c : Col) : rot c .x = c := rfl
@[simp] theorem rot_succ (i c : Col) : rot i (succ c) = succ (rot i c) := by
  cases i <;> cases c <;> rfl
@[simp] theorem rot_pred (i c : Col) : rot i (pred c) = pred (rot i c) := by
  cases i <;> cases c <;> rfl
theorem rot_rot (i j c : Col) : rot i (rot j c) = rot (rot i j) c := by
  cases i <;> cases j <;> cases c <;> rfl
@[simp] theorem rot_back (i c : Col) : rot i (rot (inv i) c) = c := by
  cases i <;> cases c <;> rfl
@[simp] theorem back_rot (i c : Col) : rot (inv i) (rot i c) = c := by
  cases i <;> cases c <;> rfl
theorem hue_hue (i j : Col) (s : Ink) : hue i (hue j s) = hue (rot i j) s := by
  cases i <;> cases j <;> cases s <;> rfl
@[simp] theorem hue_zero (i : Col) : hue i .o = .o := rfl
@[simp] theorem hue_x (s : Ink) : hue .x s = s := by cases s <;> rfl
@[simp] theorem hue_back (i : Col) (s : Ink) : hue i (hue (inv i) s) = s := by
  cases i <;> cases s <;> rfl
@[simp] theorem back_hue (i : Col) (s : Ink) : hue (inv i) (hue i s) = s := by
  cases i <;> cases s <;> rfl
theorem dye_twin (i : Col) (s t : Ink) : dye i (twin s t) = twin (hue i s) (hue i t) := by
  cases i <;> cases s <;> cases t <;> rfl
theorem dye_dye (i j : Col) (s : Tone) : dye i (dye j s) = dye (rot i j) s := by
  cases s with
  | one s => simp only [dye,hue_hue]
  | two r s =>
    change dye i (twin (hue j r) (hue j s)) = twin _ _
    rw [dye_twin,hue_hue,hue_hue]
theorem dye_fixed (i : Col) (s : Tone) (l : Ink) :
    (dye i s).has (hue i l) = s.has l := by
  cases i <;> cases l <;> (cases s with
    | one t => cases t <;> rfl
    | two p q => cases p <;> cases q <;> rfl)

end Crown.Frame.Sight
