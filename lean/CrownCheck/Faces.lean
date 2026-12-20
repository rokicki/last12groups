import Crown.Input1
import Crown.EndInput

/-! Evaluation of the plain and degree-four tests. -/
namespace Crown.Frame.One

theorem plain_table : allPlains prices := by native_decide
theorem four_table : allFours prices ends := by native_decide

#print axioms plain_table
#print axioms four_table

end Crown.Frame.One
