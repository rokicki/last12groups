import Five.RimTest
import Five.Directory
import Five.PriceFile
open Crown Crown.Frame Crown.Frame.Sight
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem links_table : linksTest directory tariffs := by native_decide
#print axioms links_table
