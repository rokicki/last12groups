import Five.Perspective
/-! Canonical spoke descriptions. A heavy vertex has degree at least
ten. The four bits stay separate from the untagged key. -/
namespace Crown.Frame.Sight
open List Col
variable {α : Type} {u v : Nat} {c : Col} {s t : Tone}

open Class12 (roll)

structure Wing where
  star : Star
  heavy : Bool
  deriving Repr, DecidableEq, Hashable, Inhabited

def Wing.next (p : Wing) : Wing := ⟨roll p.star,p.heavy⟩
def Wing.prev (p : Wing) : Wing := ⟨unroll p.star,p.heavy⟩
def Wing.tint (i : Col) (p : Wing) : Wing := ⟨Sight.tint i p.star,p.heavy⟩
def Wing.mirror (p : Wing) : Wing := ⟨Sight.mirror p.star,p.heavy⟩
def Wing.four (p : Wing) : Bool := p.star.length == 4
def Wing.high (p : Wing) : Bool := p.star.isEmpty

structure Key where
  a : Star
  b : Star
  l : Star
  r : Star
  p : Tone
  q : Tone
  e : Option Tone
  f : Option Tone
  deriving Repr, DecidableEq, Hashable, Inhabited

structure Edge where
  a : Wing
  b : Wing
  l : Wing
  r : Wing
  p : Tone
  q : Tone
  e : Option Tone
  f : Option Tone
  deriving Repr, DecidableEq, Hashable, Inhabited

def order (t : Tone) := t.first.code * 5 +
  (if t.pair then t.last.code + 1 else 0)

namespace Edge
def key (d : Edge) : Key := ⟨d.a.star,d.b.star,d.l.star,d.r.star,d.p,d.q,d.e,d.f⟩
def mask (d : Edge) : Nat := d.a.heavy.toNat + 2*d.b.heavy.toNat +
  4*d.l.heavy.toNat + 8*d.r.heavy.toNat
def mirror (d : Edge) : Edge :=
  ⟨d.a.mirror,d.b.mirror,d.r.mirror,d.l.mirror,d.q,d.p,d.f,d.e⟩
def tint (i : Col) (d : Edge) : Edge :=
  ⟨d.a.tint i,d.b.tint i,d.l.tint i,d.r.tint i,dye i d.p,dye i d.q,
    d.e.map (dye i),d.f.map (dye i)⟩
def reverse (d : Edge) : Edge := ⟨d.b,d.a,d.r.next,d.l.prev,d.q,d.p,d.f,d.e⟩
def direct (h : Bool) (d : Edge) := if h then d else d.reverse.tint .y
def canon (d : Edge) := if order d.p < order d.q then d else d.mirror
def normal (h : Bool) (d : Edge) := (d.direct h).canon
end Edge

theorem order_inj {s t : Tone} (h : order s = order t) : s=t := by
  cases s with
  | one a =>
    cases t with
    | one b => revert h;cases a <;> cases b <;> decide
    | two b c => revert h;cases a <;> cases b <;> cases c <;> decide
  | two a b =>
    cases t with
    | one c => revert h;cases a <;> cases b <;> cases c <;> decide
    | two c d =>
      revert h
      cases a <;> cases b <;> cases c <;> cases d <;> decide

end Crown.Frame.Sight
