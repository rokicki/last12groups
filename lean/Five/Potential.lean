import Five.TurnBound

/-! A suggested potential is computed by short Bellman searches in
the two directions. The proof uses only the explicit inequalities. -/
namespace Crown.Frame.Sight
open List Col
variable {α : Type} {u v : Nat} {c : Col} {s t : Tone}

open Class12 (roll)

variable {P : Fees} {C : Registry} {S : Stock} {b : Bundle} {p : Pin} {G : Graph} {e : Line}

variable {s : Loop} {k : Nat} {x y z : Int} {a d i j : Nat}

variable {n : Nat} {l : List Arc} {r : Arc}

def Arc.gain (r : Arc) := 13*r.fee - 10*unitFee
def Arc.corrected (v : Nat → Int) (r : Arc) :=
  v r.dst - v r.src - r.gain

namespace Bellman

abbrev Values := Std.HashMap Nat Int

def update (dir : Bool) (p : Bool × Values) (r : Arc) :=
  let i := if dir then r.src else r.dst
  let j := if dir then r.dst else r.src
  let y := p.2.getD i 0 + r.gain
  if p.2.getD j 0 < y then (true,p.2.insert j y) else p

def seek (dir : Bool) (l : List Arc) (v : Values) : Nat → Values
  | 0 => v
  | n+1 =>
    let p := l.foldl (update dir) (false,v)
    if p.1 then seek dir l p.2 n else p.2

def credit (l : List Arc) (limit : Nat := 64) :=
  let f := seek true l ∅ limit
  let g := seek false l ∅ limit
  (f,g)

def value (c : Values × Values) (i : Nat) := (c.1.getD i 0 - c.2.getD i 0)/2

end Bellman

def baseline (i : Col) (t : Tone) := min (entry .C5 t.first i) (entry .C5 t.last i) - 1
def Glyph.step (g : Glyph) := signed g.h (baseline .x g.tone)

structure Leg where
  src : Nat
  dst : Nat
  jump : Int
  loss : Int
  glyph : Glyph
  deriving Inhabited, Repr, DecidableEq, Hashable

def reduced (v : Nat → Int) (r : Arc) : Leg :=
  ⟨r.src,r.dst,r.glyph.step,r.corrected v,r.glyph⟩

def Leg.paid (e : Leg) := decide (0 ≤ e.loss ∧ -2 ≤ e.jump ∧ e.jump ≤ 2)

def residuals (l : List Arc) :=
  let v := Bellman.credit l
  l.map (reduced (Bellman.value v))

end Crown.Frame.Sight
