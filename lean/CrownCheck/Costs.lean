import CrownCheck.Small
import CrownCheck.High
import CrownCheck.Rims
import CrownCheck.Faces
import Crown.Budgets

namespace Crown.Frame
open Crown.Frame.One

theorem one_costs : Net.ExpenseTests prices Packet.firstDisks.table :=
  ⟨small_table,high_table⟩

#print axioms one_costs
end Crown.Frame
