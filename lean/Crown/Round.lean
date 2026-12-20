import Crown.ThreeStars
/-! Adjacencies around finite cyclic lists. -/
namespace Crown.Frame
open List
open Class12 (roll roll_perm)
variable {α β : Type} {a b c : α} {L M N : List α} {p : α -> α -> Prop}

def through (p : α -> α -> Prop) (a : α) : List α -> α -> Prop
  | [], b => p a b
  | x::L, b => p a x ∧ through p x L b

def Round (p : α -> α -> Prop) : List α -> Prop
  | [] => True
  | a::L => through p a L a

@[simp] theorem through_nil : through p a [] b ↔ p a b := Iff.rfl
@[simp] theorem through_cons : through p a (c::L) b ↔ p a c ∧ through p c L b := Iff.rfl
@[simp] theorem round_cons : Round p (a::L) ↔ through p a L a := Iff.rfl

theorem through_split : through p a (L++c::M) b ↔ through p a L c ∧ through p c M b := by
  induction L generalizing a with
  | nil => rfl
  | cons x L ih => simp only [cons_append,through_cons,ih,and_assoc]

theorem round_split : Round p (a::L ++ b::M) ↔ through p a L b ∧ through p b M a := by
  exact through_split

theorem Round.turn (h : Round p (L++M)) : Round p (M++L) := by
  cases L with
  | nil => simpa using h
  | cons a L =>
    cases M with
    | nil => simpa using h
    | cons b M => exact round_split.mpr (round_split.mp h).symm

theorem through_map {q : β -> β -> Prop} {f : α -> β} :
    through q (f a) (L.map f) (f b) ↔ through (fun u v => q (f u) (f v)) a L b := by
  induction L generalizing a with
  | nil => rfl
  | cons x L ih => simp only [map_cons,through_cons,ih]

theorem round_map {q : β -> β -> Prop} {f : α -> β} :
    Round q (L.map f) ↔ Round (fun u v => q (f u) (f v)) L := by
  cases L with
  | nil => rfl
  | cons => exact through_map

theorem through_near {v : α -> α} (h : (a::L).map v=L++[b]) :
    through p a L b ↔ ∀ x ∈ a::L, p x (v x) := by
  induction L generalizing a with
  | nil =>
    rw [map_cons,map_nil,nil_append,cons.injEq] at h
    simp [h.1]
  | cons c L ih =>
    rw [map_cons,cons_append,cons.injEq] at h
    rw [through_cons,forall_mem_cons,ih h.2,h.1]

theorem round_near {v : α -> α} (h : L.map v = roll L) :
    Round p L ↔ ∀ x ∈ L, p x (v x) := by
  cases L with
  | nil => simp [Round]
  | cons => exact through_near h

def steps (f : α -> α -> Bool) (a : α) : List α -> α -> Bool
  | [], b => f a b
  | x::L, b => f a x && steps f x L b

def circuit (f : α -> α -> Bool) : List α -> Bool
  | [] => true
  | a::L => steps f a L a

@[simp] theorem steps_iff {f : α -> α -> Bool} :
    steps f a L b ↔ through (fun x y => f x y) a L b := by
  induction L generalizing a with
  | nil => rfl
  | cons x L ih => simp only [steps,Bool.and_eq_true,ih,through_cons]

@[simp] theorem circuit_iff {f : α -> α -> Bool} :
    circuit f L ↔ Round (fun x y => f x y) L := by
  cases L with
  | nil => simp [Round,circuit]
  | cons => exact steps_iff
end Crown.Frame
