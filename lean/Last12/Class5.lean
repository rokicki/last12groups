import FiveCheck.Basis
import FiveCheck.Columns
import FiveCheck.Keys
import FiveCheck.Directory
import FiveCheck.Budgets
import FiveCheck.RimTest
import Five.Euler

import Last12.Cyclic

/-! Four literal presentations of class 5, with the generator
of infinite order specified in each presentation. -/
namespace Last12.Class5
open Crown Crown.Census Crown.Frame Crown.Frame.Sight

theorem consistent_five : NoCharge five := by
  obtain ⟨l,w⟩ := Bool.and_eq_true_iff.mp columns_table
  apply class_five (C:=directory) (P:=tariffs) (fun _ t => checked_disks t) basis_table
  · simp only [directory]
    exact l
  · simp only [directory]
    exact w
  · exact keys_table
  · exact directory_table
  · exact budget_table
  · exact links_table

theorem distinct_powers :
    Distinct row2895 .b ∧ Distinct row27490 .c ∧
    Distinct row34884 .b ∧ Distinct row34888 .b :=
  generators_five consistent_five

theorem infinite :
    Infinite row2895 ∧ Infinite row27490 ∧ Infinite row34884 ∧ Infinite row34888 :=
  from_five consistent_five

theorem two_powers : Cyclic.TwoPowers .C5 :=
  Cyclic.two_powers five five_sep (consistent five_sep consistent_five)

#print axioms two_powers
#print axioms distinct_powers
#print axioms infinite

end Last12.Class5
