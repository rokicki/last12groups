import Five.Charges

/-! Record a deduction by its group position and a possible missed
payment by its pin. Both carry the ordered pair of spoke magnitudes.
Try both spokes at an omitted corner. -/
namespace Crown.Frame.Sight
open List Col
variable {α : Type} {u v : Nat} {c : Col} {s t : Tone}

open Class12 (roll)

variable {P : Fees} {C : Registry} {S : Stock} {b : Bundle} {p : Pin} {G : Graph} {e : Line}


namespace Bundle

def except (P : Fees) (b : Bundle) (p : Pin) :=
  P.odd (peek b.q p.1) (b.past p).2 p.2

def missed (P : Fees) (b : Bundle) :=
  (pegs b.ss).flatMap fun p =>
    if b.except P p then [(b.angle p,b.idAt p),(b.angle p,b.idAt (b.past p))]
    else []

def billed (P : Fees) (b : Bundle) :=
  ((rims b.n).filter fun s => decide (0 < b.request P s)).map fun s => (b.rimAt s,b.post s.1)

end Bundle

def missing (P : Fees) (S : Stock) :=
  (harvest S.low (Bundle.missed P)).toList

def deductions (P : Fees) (S : Stock) :=
  (harvest S.low (Bundle.billed P)).toList

def rimTest (C : Registry) (P : Fees) (S : Stock) :=
  let m := gather Prod.fst Prod.snd (missing P S)
  (deductions P S).all fun (key,r) =>
    (choices m key).all fun v =>
      !(C.signedAt r.idAt == -C.signedAt v) || r.denies C v

theorem missed_mem {q : Pin} (m : b ∈ S.low) (v : p ∈ pegs b.ss) (e : b.except P p)
    (u : q=p ∨ q=b.past p) : (b.angle p,b.idAt q) ∈ missing P S := by
  apply Std.HashSet.mem_toList.mpr
  apply in_harvest
  refine .inr ⟨_,m,?_⟩
  apply over_cases v
  rw [ite_eq_left e]
  rcases u with rfl|rfl <;> simp

theorem billed_mem {j : Coupling} (m : b ∈ S.low) (u : j ∈ rims b.n)
    (h : 0 < b.request P j) : (b.rimAt j,b.post j.1) ∈ deductions P S :=
  Std.HashSet.mem_toList.mpr (in_harvest (.inr
    ⟨_,m,mem_map_of_mem (mem_filter.mpr ⟨u,decide_eq_true h⟩)⟩))

theorem no_skip {r : Post} {u : Pin} (g : rimTest C P S) (m : (p,r) ∈ deductions P S)
    (h : (p,u) ∈ missing P S) (e : C.signedAt r.idAt = -C.signedAt u) :
    r.denies C u := by
  have a := pass_case g m
  have y := pass_case a (gather_mem Prod.fst Prod.snd h)
  simpa [e] using y

def linksTest (C : Registry) (P : Fees) :=
  let S := retained C
  edgeTest C P S && rimTest C P S

end Crown.Frame.Sight
