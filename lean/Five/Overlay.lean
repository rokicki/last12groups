import Five.Sight

/-! Propagating the equality of two faces through every side known
on both of them. Only conflicting labels can rule out an assignment.
Running out of fuel just leaves a weaker partial graph. -/
namespace Crown.Frame.Sight
open List Col
variable {α : Type} {u v : Nat} {c : Col} {s t : Tone}

variable {W : World α} {a : α} {k m : Cell} {L : List Fact}

abbrev Board := Std.HashMap Nat Record
namespace Board
variable {B : Board} {e : Fact}

def Known (B : Board) (W : World α) (a : α) : Prop :=
  ∀ u, (B.getD u {}).Known W a u

theorem blank (W : World α) (a : α) : Known ∅ W a := by
  intro u
  rw [Std.HashMap.getD_empty]
  refine ⟨⟨fun _ h => by contradiction,fun c _ => ?_⟩,fun _ h => by contradiction⟩
  cases c <;> intro h <;> contradiction

theorem Known.put {r : Record} (h : Known B W a) (g : r.Known W a u) :
    Known (B.insert u r) W a := by
  intro v
  rw [Std.HashMap.getD_insert]
  split
  next e => exact beq_iff_eq.mp e ▸ g
  · exact h v

def find (B : Board) (u : Nat) : Nat → Nat
  | 0 => u
  | n+1 =>
    match (B.getD u {}).parent with
    | none => u
    | some v => find B v n

def root (B : Board) (u : Nat) := find B u 128
def get (B : Board) (u : Nat) := (B.getD (root B u) {}).cell

theorem Known.resolve (h : Known B W a) (u n : Nat) :
    W.locate a (find B u n) = W.locate a u := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih =>
    rw [find]
    split
    · rfl
    next v m => exact (ih v).trans ((h u).2 v m)

theorem Known.get (h : Known B W a) (u : Nat) : (get B u).Known W a u :=
  (h (root B u)).1.cast (h.resolve _ _)

def push (B : Board) (i : Nat) (k : Cell) (L : List Fact) : Option (Board × List Fact) :=
  let m := (B.getD i {}).cell
  if m.safe k then some (B.insert i ⟨m.mix k,none⟩,m.extra k L)
  else none

def tick (B : Board) (L : List Fact) : Fact → Option (Board × List Fact)
  | .add u k => push B (root B u) k L
  | .link u v =>
    let i := root B u
    let j := root B v
    if i=j then some (B,L)
    else push (B.insert j ⟨{},some i⟩) i (B.getD j {}).cell L

def run (B : Board) (L : List Fact) : Nat → Option Board
  | 0 => some B
  | n+1 =>
    match L with
    | [] => some B
    | e::t =>
      match tick B t e with
      | none => none
      | some (C,J) => run C J n

theorem Known.push (h : Known B W a) (g : k.Known W a u) (z : Truth W a L) :
    ∃ C J, push B u k L = some (C,J) ∧ Known C W a ∧ Truth W a J := by
  have m := (h u).1
  unfold Board.push
  simp only [m.safe g,↓reduceIte,Option.some.injEq,Prod.mk.injEq]
  exact ⟨_,_,⟨rfl,rfl⟩,h.put ⟨m.mix g,fun _ e => by contradiction⟩,z.extra m g⟩

theorem Known.tick (h : Known B W a) (z : Truth W a (e::L)) :
    ∃ C J, tick B L e = some (C,J) ∧ Known C W a ∧ Truth W a J := by
  obtain ⟨g,w⟩ := forall_mem_cons.mp z
  cases e with
  | add i k =>
    exact h.push (Cell.Known.cast g (h.resolve i 128).symm) w
  | link i j =>
    have eq : W.locate a (root B i) = W.locate a (root B j) :=
      (h.resolve _ _).trans (Eq.trans g (h.resolve _ _).symm)
    rw [Board.tick]
    split
    · exact ⟨_,_,rfl,h,w⟩
    · have p : Record.Known W a (root B j) ⟨{},some (root B i)⟩ := by
        have b := (blank W a (root B j)).1
        rw [Std.HashMap.getD_empty] at b
        exact ⟨b,fun v e => (Option.some.inj e) ▸ eq⟩
      exact (h.put p).push ((h (root B j)).1.cast eq.symm) w

theorem Known.run (h : Known B W a) (z : Truth W a L) (n : Nat) :
    ∃ C, run B L n = some C ∧ Known C W a := by
  induction n generalizing B L with
  | zero => exact ⟨_,rfl,h⟩
  | succ n ih =>
    cases L with
    | nil => exact ⟨_,rfl,h⟩
    | cons e L =>
      obtain ⟨C,J,r,q,k⟩ := h.tick z
      rw [Board.run,r]
      exact ih q k

def overlay (L : List Fact) := run ∅ L (5*L.length + 10)

theorem certified (z : Truth W a L) : ∃ B, overlay L = some B ∧ Known B W a :=
  (blank W a).run z _

end Board
end Crown.Frame.Sight
