import Five.HighCost

/-! The first of the two large price checks. Share the construction
of the full stock between the three tests. -/
namespace Crown.Frame.Sight
open List Col
variable {α : Type} {u v : Nat} {c : Col} {s t : Tone}

open Class12 (roll)

variable {P : Fees} {C : Registry} {S : Stock} {b : Bundle} {p : Pin} {G : Graph} {e : Line}


def budgetTest (C : Registry) (P : Fees) :=
  let S := retained C
  lowTest P S && angleTest C P S && highTest C P S

theorem budgets (q : budgetTest C P) :
    lowTest P (retained C) ∧ angleTest C P (retained C) ∧ highTest C P (retained C) := by
  simp only [budgetTest,Bool.and_eq_true,and_assoc] at q
  exact q

end Crown.Frame.Sight
