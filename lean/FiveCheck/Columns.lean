import Five.Columns
import Crown.Certified
open Crown Crown.Frame Crown.Frame.Sight
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem columns_table : listTest (catalog .C5) &&
    collect basisList (catalog .C5) (exclusions .C5) lows := by native_decide
#print axioms columns_table
