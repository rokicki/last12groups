import Five.Numbers
open Crown.Frame.Sight
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem basis_table : complete basis := by native_decide
#print axioms basis_table
