import Class12.Basic

/-!
Keep the degree-two vertices in the data structure. Tags 5 and 7
refer to the second half of a double arc, tags 11 and 12 to its first
half. The extra vertex gets weights 3 and 9, and each second half has
budget 6 on each side. This preserves both the total and the local
inequalities of the suppressed map.
-/
namespace Class12

abbrev Slot := Fin 5
abbrev Tag := Fin 13
abbrev Res := Fin 6

/-- The two choices in the statement are false for q = 2 and true for q = 3. -/
def exponent (m : Bool) : Nat := if m then 3 else 2

def turn (m : Bool) (i : Slot) : Nat :=
  [0,0,4,1,exponent m][i.val]?.getD 0

def jump (m : Bool) (i : Slot) : Nat := 1 + 4 * turn m i

def afterSlot (i : Slot) : Slot := [1,2,3,0,4][i.val]?.getD 0

def slot (i : Tag) : Slot := [0,1,2,3,0,2,3,1,2,3,4,1,0][i.val]?.getD 0
def nextTag (i : Tag) : Tag := [1,2,3,0,11,6,4,8,9,12,10,5,7][i.val]?.getD 0
def budget (i : Tag) : Nat := [3,3,1,5,1,6,1,6,1,5,6,4,0][i.val]?.getD 0
def first (i : Tag) : Prop := i.val ≥ 11
def second (i : Tag) : Prop := i = 5 ∨ i = 7

instance (i : Tag) : Decidable (first i) := inferInstanceAs (Decidable (i.val ≥ 11))
instance (i : Tag) : Decidable (second i) := inferInstanceAs (Decidable (i = 5 ∨ i = 7))

def exterior (m : Bool) (i : Nat) : Nat :=
  if m then [36,16,15,47,34,0,16,0,25,45][i]?.getD 0
  else [63,53,51,72,61,0,52,0,51,74][i]?.getD 0

def interior : List (List Nat) := [
  [ 0,15,11,33, 0, 0,13, 0,11,35],
  [15, 0,11,33,11, 0,13, 0,11,35],
  [11,11, 0,33,11, 0,11, 0, 0,33],
  [33,33,33, 0,51, 0, 0, 0,33, 0],
  [ 0,11,11,51, 0, 0,11, 0,11,51],
  [ 0, 0, 0, 0, 0, 0, 0,93, 0, 0],
  [13,13,11, 0,11, 0, 0, 0,11, 0],
  [ 0, 0, 0, 0, 0,93, 0, 0, 0, 0],
  [11,11, 0,33,11, 0,11, 0, 0,33],
  [35,35,33, 0,51, 0, 0, 0,33, 0]]

def entry (m : Bool) (i j : Tag) : Nat :=
  if i.val = 10 then exterior m j.val
  else if j.val = 10 then exterior m i.val
  else if i.val + j.val = 23 then 13
  else ((interior[i.val]?.getD [])[j.val]?).getD 0

/-- An impossible matching is assigned prohibitive costs on both ends. -/
def initCost (m : Bool) (i j : Tag) : Nat :=
  if entry m i j = 0 then 12 else entry m i j / 10
def termCost (m : Bool) (i j : Tag) : Nat :=
  if entry m i j = 0 then 12 else entry m i j % 10

def Allowed (i j : Tag) : Prop :=
  slot i ≠ slot j ∧ (first i ↔ first j) ∧ (second i ↔ second j)

instance (i j : Tag) : Decidable (Allowed i j) := by unfold Allowed; infer_instance

theorem budget_bound : ∀ (m : Bool) (i j : Tag), Allowed i j →
    initCost m i j + termCost m i j ≤ budget i + budget j := by
  decide +kernel

theorem fixed_bound : ∀ (m : Bool) (i j : Tag), Allowed i j → first i →
    termCost m i j + initCost m (nextTag i) (nextTag j) = 12 := by
  decide +kernel

theorem second_next : ∀ i : Tag, second (nextTag i) ↔ first i := by decide

theorem slot_limit : ∀ (m : Bool) (i j : Slot), i ≠ j → jump m i = jump m j →
    ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)) ∧
      jump m (afterSlot i) ≠ jump m (afterSlot j) := by decide +kernel

def delta (m : Bool) (u : Res) (i j : Tag) : Res :=
  ⟨(u.val + turn m (slot j) + 6 - turn m (slot i)) % 6, Nat.mod_lt _ (by decide)⟩

/-- The following two costs apply on vertex cycles of length at least two. -/
def across (m : Bool) (i j : Tag) := if first i then 12 else termCost m i j
def along (m : Bool) (j k : Tag) := initCost m (nextTag k) (nextTag j)

end Class12
