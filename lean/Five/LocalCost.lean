import Five.Fees

/-! The budget test for a low singleton or group. Boundary
spokes pay edge prices. Every position pays corner prices. -/
namespace Crown.Frame.Sight
open List Col
variable {α : Type} {u v : Nat} {c : Col} {s t : Tone}

open Class12 (roll)

variable {P : Fees} {C : Registry} {S : Stock} {b : Bundle} {p : Pin} {G : Graph} {e : Line}


namespace Bundle
def n (b : Bundle) := b.ss.length
def member (b : Bundle) := !(b.n == 1)
def idAt (b : Bundle) (p : Pin) : Pin := (peek b.q p.1,p.2)
def width (b : Bundle) (p : Pin) := (peek b.ss p.1).length
def past (b : Bundle) (p : Pin) : Pin := (p.1,prevN (b.width p) p.2)
def future (b : Bundle) (p : Pin) : Pin := (p.1,nextN (b.width p) p.2)
def w (b : Bundle) (p : Pin) := valAt b.ss p
def leftCode (b : Bundle) (p : Pin) := b.w (b.past p)
def rightCode (b : Bundle) (p : Pin) := b.w (b.future p)
def angle (b : Bundle) (p : Pin) := knot (b.leftCode p) (b.w p)
def rimAt (b : Bundle) (s : Coupling) := knot (-b.w s.1) (-b.w s.2)

def edge (b : Bundle) (P : Fees) (p : Pin) :=
  if inside b.n p then 0 else P.edge (b.w p) + P.extra (b.idAt p) b.member

def anglePay (b : Bundle) (P : Fees) (p : Pin) :=
  let r := b.angle p
  P.bend r + P.tipFee r + P.receipt (peek b.q p.1) (b.past p).2 p.2 r

def cost (b : Bundle) (P : Fees) (p : Pin) :=
  b.edge P p + b.anglePay P p + P.triple (b.leftCode p) (b.w p) (b.rightCode p)

def request (b : Bundle) (P : Fees) (s : Coupling) := P.rimFee (b.rimAt s)
def expenses (b : Bundle) (P : Fees) := ((pegs b.ss).map (b.cost P)).sum
def requests (b : Bundle) (P : Fees) := ((rims b.n).map (b.request P)).sum
def limit (b : Bundle) := (b.ss.map (fun l => allowance l.length)).sum
def over (b : Bundle) (P : Fees) := b.expenses P - b.requests P - b.limit

end Bundle

def lowTest (P : Fees) (S : Stock) := S.low.all (fun b => decide (b.over P ≤ 0))

theorem affordable (q : lowTest P S) (e : b ∈ S.low) :
    b.expenses P - b.requests P ≤ b.limit := by
  have k := all_eq_true.mp q _ e
  have h := of_decide_eq_true k
  unfold Bundle.over at h;omega

end Crown.Frame.Sight
