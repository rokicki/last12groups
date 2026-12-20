import Five.PruneGraph

/-! The integer prices. No assumptions are made about the values
of any of the input tables. Nonnegative entries are read as naturals. -/
namespace Crown.Frame.Sight
open List Col
variable {α : Type} {u v : Nat} {c : Col} {s t : Tone}

open Class12 (roll)


def unitFee : Int := 13000000000000
def allowance (n : Nat) : Int := ((n:Int)-6)*unitFee

def knot (a b : Int) : Pin := if a<0 then (a.natAbs,b.natAbs) else (b.natAbs,a.natAbs)
def pairKey (a b : Nat) : Pin := (min a b,max a b)

structure Fees where
  basic : Std.HashMap Nat Int
  low : Std.HashMap Pin Int
  single : Std.HashMap Pin Int
  member : Std.HashMap Pin Int
  high : Std.HashMap Nat Int
  special : Std.HashMap (Nat × Pin) Int
  angle : Std.HashMap Pin Int
  rim : Std.HashMap Pin Nat
  exempt : Std.HashSet (Nat × Pin)
  apex : Std.HashMap Pin Nat
  band : Std.HashMap (Int × Pin) Int
  focus : Std.HashSet Nat

namespace Fees
variable (P : Fees)

def edge (w : Int) := signed (decide (0<w)) (P.basic.getD w.natAbs 0)

def extra (point : Pin) (g : Bool) :=
  P.low.getD point 0 + (if g then P.member else P.single).getD point 0

def upper (j k e : Nat) :=
  P.special.getD (j,k,e) (P.high.getD e 0)

def bend (r : Pin) := P.angle.getD r 0
def rimFee (r : Pin) : Int := (P.rim.getD r 0 : Nat)
def tipFee (r : Pin) : Int := (P.apex.getD r 0 : Nat)
def odd (i j k : Nat) := P.exempt.contains (i,pairKey j k)
def receipt (i j k : Nat) (r : Pin) := if P.odd i j k then 0 else P.rimFee r

def marked (w : Int) := P.focus.contains w.natAbs
def bandFee (w : Int) (r : Pin) :=
  if P.marked w then P.band.getD (w,r) 0 else 0
def triple (u w v : Int) := P.bandFee w (pairKey u.natAbs v.natAbs)

def joint (u w : Int) := P.bend (knot u w) + P.rimFee (knot u w)
def main (j k : Nat) (w : Int) := P.edge w + P.upper j k (w.natAbs/16)

theorem edge_neg {w : Int} (h : w≠0) : P.edge (-w) = -P.edge w := by
  have f : decide (0 < -w) = !(decide (0 < w)) := by apply Bool.eq_iff_iff.mpr;simp;omega
  rw [edge,edge,Int.natAbs_neg,f,opposite]

theorem rim_pos (r : Pin) : 0 ≤ P.rimFee r := Int.natCast_nonneg _
theorem tip_pos (r : Pin) : 0 ≤ P.tipFee r := Int.natCast_nonneg _
theorem receipt_pos (i j k : Nat) (r : Pin) : 0 ≤ P.receipt i j k r := by
  unfold receipt;split
  · exact Int.le_refl _
  · exact P.rim_pos _

theorem receipt_symm (i j k : Nat) (r : Pin) :
    P.receipt i j k r = P.receipt i k j r := by
  simp only [receipt,odd,pairKey,Nat.min_comm j k,Nat.max_comm j k];rfl
theorem triple_symm (u v w : Int) : P.triple u w v = P.triple v w u := by
  rw [triple,triple,pairKey,pairKey,Nat.min_comm u.natAbs v.natAbs,Nat.max_comm u.natAbs v.natAbs]

end Fees
end Crown.Frame.Sight
