import Five.History

/-! The cyclic history at each spoke gives a closed walk in the
graph with prices. Each triple is charged one position later. -/
namespace Crown.Frame.Sight
open List Col
variable {α : Type} {u v : Nat} {c : Col} {s t : Tone}

open Class12 (roll)

variable {P : Fees} {C : Registry} {S : Stock} {b : Bundle} {p : Pin} {G : Graph} {e : Line}

variable {s : Loop} {k : Nat} {x y z : Int} {a d i j : Nat}

namespace Loop
def kept (P : Fees) (G : Graph) (s : Loop) (k : Nat) :=
  arrive P (s.left k).code (s.word k) ((s.edge k).alert P G.after)

def joint (P : Fees) (s : Loop) (k : Nat) :=
  P.joint (s.left k).code (s.word k)

def triple (P : Fees) (s : Loop) (k : Nat) :=
  P.triple (s.left k).code (s.word k) (s.right k).code

def main (P : Fees) (s : Loop) (k : Nat) :=
  P.main s.j (s.edge k).pos (s.word k)

def weighted (P : Fees) (G : Graph) (s : Loop) (k : Nat) : Arc :=
  ⟨station (s.edge k).src (s.kept P G (prevN s.n k)),
   station (s.edge k).dst (s.kept P G k),
   (s.edge k).pos,
   s.main P k + (s.joint P k + s.triple P (prevN s.n k)), (s.edge k).glyph⟩

def bill (P : Fees) (s : Loop) (k : Nat) :=
  s.main P k + s.joint P k + s.triple P k

def expenses (P : Fees) (s : Loop) := ((range s.n).map (s.bill P)).sum

theorem linked (c : s.Closed) (h : k<s.n) (P : Fees) (G : Graph) :
    (s.weighted P G k).dst = (s.weighted P G (nextN s.n k)).src := by
  rw [weighted,weighted,c k h,prevN_next h]

theorem expanded (c : s.Closed) (f : s.Follows G) (h : k<s.n) (P : Fees) :
    s.weighted P G k ∈ G.expand P := by
  let i := prevN s.n k
  have v := memories_mem (P:=P) (f.2 i (prevN_lt h)) (entry c f (prevN_lt h))
  have t := to_left c h
  change (s.edge i).dst = (s.edge k).src at t
  rw [t] at v
  have w : (s.edge k).code ∈ choices G.after (s.edge i).dst := by
    rw [t];exact in_unique _ _ (f.2 k h)
  apply over_cases (f.2 k h)
  refine mem_map.mpr ⟨_,v,?_⟩
  have a : (s.right i).code=(s.edge k).code := by rw [right,show nextN s.n i=k from nextN_prev h]
  simp only [lifted,weighted,main,joint,triple,Line.alert,word,f.1,
    next_history w,charge_eq w,kept,left,Arc.mk.injEq]
  rw [a]
  exact ⟨rfl,rfl,trivial,rfl,trivial⟩

end Loop

end Crown.Frame.Sight
