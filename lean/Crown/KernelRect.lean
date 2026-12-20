import Crown.Identify

namespace Crown.Frame.One

set_option maxHeartbeats 3000000 in
theorem checked_rectangles : recognizers := by decide +kernel

#print axioms checked_rectangles

end Crown.Frame.One
