import Crown.Palette

/-! A partial view of a dual graph. An address is a walk from its
root. Equalities identify addresses that stand for the same face. -/
namespace Crown.Frame.Sight
open List Col
variable {α : Type} {u v : Nat} {c : Col} {s t : Tone}

structure World (α : Type) where
  tone : α → Tone
  step : α → Col → α
  back : ∀ a c, step (step a c) c = a

def addr (n : Nat) (c : Col) := 4*n + match c with
  | .x => 1 | .y => 2 | .z => 3

def digit (n : Nat) : Col :=
  if n % 4 = 1 then .x else if n % 4 = 2 then .y else .z

namespace World
variable (W : World α) (a : α)

def locate (n : Nat) : α :=
  if h : n = 0 then a else W.step (locate (n/4)) (digit n)
termination_by n
decreasing_by omega

@[simp] theorem base : W.locate a 0 = a := by rw [locate,dite_eq_left rfl]

@[simp] theorem walk (n : Nat) (c : Col) :
    W.locate a (addr n c) = W.step (W.locate a n) c := by
  have ne : addr n c ≠ 0 := by cases c <;> simp only [addr] <;> omega
  have k : addr n c / 4 = n := by cases c <;> simp only [addr] <;> omega
  have m : digit (addr n c) = c := by
    cases c <;> unfold digit addr <;> simp <;> split <;> first | rfl | omega | split <;> first | rfl | omega
  rw [locate,dite_eq_right ne,k,m]
end World

structure Cell where
  tone : Option Tone := none
  left : Option Nat := none
  mid : Option Nat := none
  right : Option Nat := none
  deriving Repr, Inhabited

def Cell.exit (k : Cell) : Col → Option Nat
  | .x => k.left
  | .y => k.mid
  | .z => k.right

def door (c : Col) (n : Nat) : Cell :=
  match c with
  | .x => { left := some n }
  | .y => { mid := some n }
  | .z => { right := some n }

def Cell.mix (k m : Cell) : Cell :=
  ⟨k.tone.or m.tone,k.left.or m.left,k.mid.or m.mid,k.right.or m.right⟩

def Cell.safe (k m : Cell) : Bool :=
  match k.tone,m.tone with
  | some a,some b => a == b
  | _,_ => true

structure Record where
  cell : Cell := {}
  parent : Option Nat := none
  deriving Repr, Inhabited

inductive Fact where
  | add (u : Nat) (k : Cell)
  | link (u v : Nat)
  deriving Repr, Inhabited

def hit (a b : Option Nat) (L : List Fact) :=
  match a,b with
  | some i,some j => if i=j then L else Fact.link i j :: L
  | _,_ => L

def Cell.extra (k m : Cell) (L : List Fact) :=
  hit k.left m.left (hit k.mid m.mid (hit k.right m.right L))

variable {W : World α} {a : α} {k m : Cell} {L : List Fact}
def Cell.Known (W : World α) (a : α) (u : Nat) (k : Cell) : Prop :=
  (∀ t, k.tone = some t → W.tone (W.locate a u) = t) ∧
  (∀ c v, k.exit c = some v → W.step (W.locate a u) c = W.locate a v)

def Record.Known (W : World α) (a : α) (u : Nat) (r : Record) : Prop :=
  r.cell.Known W a u ∧ (∀ v, r.parent = some v → W.locate a v = W.locate a u)

def Fact.TrueAt (W : World α) (a : α) : Fact → Prop
  | .add u k => k.Known W a u
  | .link u v => W.locate a u = W.locate a v

def Truth (W : World α) (a : α) (L : List Fact) := ∀ e ∈ L, Fact.TrueAt W a e

theorem Cell.Known.cast (h : k.Known W a u) (e : W.locate a u = W.locate a v) :
    k.Known W a v := by unfold Cell.Known at *;rwa [← e]

theorem combine_opt {β : Type} {p q : Option β} {P : β → Prop}
    (h : ∀ x, p = some x → P x) (k : ∀ x, q = some x → P x) :
    ∀ x, p.or q = some x → P x := by
  cases p
  · exact k
  · exact h

theorem Cell.Known.mix (h : k.Known W a u) (g : m.Known W a u) :
    (k.mix m).Known W a u := by
  refine ⟨combine_opt h.1 g.1,fun c => ?_⟩
  have e : (k.mix m).exit c = (k.exit c).or (m.exit c) := by cases c <;> rfl
  rw [e]
  exact combine_opt (h.2 c) (g.2 c)

theorem Cell.Known.safe (h : k.Known W a u) (g : m.Known W a u) :
    k.safe m := by
  unfold Cell.safe
  split
  next s t p q => exact beq_iff_eq.mpr ((h.1 _ p).symm.trans (g.1 _ q))
  · rfl

theorem Truth.extend (z : Truth W a L) (h : k.Known W a u) (g : m.Known W a u)
    (c : Col) : Truth W a (hit (k.exit c) (m.exit c) L) := by
  unfold hit
  split
  next i j p q =>
    split
    · exact z
    · exact forall_mem_cons.mpr ⟨(h.2 c i p).symm.trans (g.2 c j q),z⟩
  · exact z

theorem Truth.extra (z : Truth W a L) (h : k.Known W a u) (g : m.Known W a u) :
    Truth W a (k.extra m L) :=
  ((z.extend h g .z).extend h g .y).extend h g .x

end Crown.Frame.Sight
