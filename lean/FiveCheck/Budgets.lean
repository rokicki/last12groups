import Five.Budgets
import Five.Directory
import Five.PriceFile
open Crown Crown.Frame Crown.Frame.Sight
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem budget_table : budgetTest directory tariffs := by native_decide
#print axioms budget_table
