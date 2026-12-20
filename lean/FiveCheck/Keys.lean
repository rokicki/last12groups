import Five.Keys
import Five.Columns
open Crown Crown.Frame Crown.Frame.Sight
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem keys_table : keyTest lows keys := by native_decide
#print axioms keys_table
