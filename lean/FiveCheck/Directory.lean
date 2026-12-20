import Five.Directory

open Crown Crown.Frame Crown.Frame.Sight
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem directory_table : directory.extra := by native_decide
#print axioms directory_table
