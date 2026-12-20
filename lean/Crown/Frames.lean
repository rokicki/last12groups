import Crown.Tables

namespace Crown
open Col

def twelve : Col -> Fin 12 -> Fin 8 -> Fin 8
  | x, n, i => #[0,1,2,3,4,5,6,7,0,2,4,5,7,6,3,1,0,4,7,6,1,3,5,2,0,7,1,3,2,5,6,4,0,1,2,5,4,6,3,7,0,2,4,6,7,3,5,1,0,4,7,3,1,5,6,2,0,7,1,5,2,6,3,4,0,1,2,6,4,3,5,7,0,2,4,3,7,5,6,1,0,4,7,5,1,6,3,2,0,7,1,6,2,3,5,4][8*n.val+i.val]!
  | y, n, i => #[0,1,2,3,4,5,6,7,0,4,7,6,3,2,1,5,0,3,5,1,6,7,4,2,0,6,2,4,1,5,3,7,0,1,7,3,4,2,6,5,0,4,5,6,3,7,1,2,0,3,2,1,6,5,4,7,0,6,7,4,1,2,3,5,0,1,5,3,4,7,6,2,0,4,2,6,3,5,1,7,0,3,7,1,6,2,4,5,0,6,5,4,1,7,3,2][8*n.val+i.val]!
  | z, n, i => #[0,1,2,3,4,5,6,7,0,3,5,2,6,1,7,4,0,2,1,5,7,3,4,6,0,5,3,1,4,2,6,7,0,1,2,3,6,5,7,4,0,3,5,2,7,1,4,6,0,2,1,5,4,3,6,7,0,5,3,1,6,2,7,4,0,1,2,3,7,5,4,6,0,3,5,2,4,1,6,7,0,2,1,5,6,3,7,4,0,5,3,1,7,2,4,6][8*n.val+i.val]!

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def cycle12 : Cycle .C1 12 where
  V := Fin 8
  run := twelve
  zero := by intro i; cases i <;> decide +kernel
  add := by intro i; cases i <;> decide +kernel
  rows := by intro s; cases s <;> decide +kernel
  sep := by intro i j; cases i <;> cases j <;> decide +kernel

def one : Frame .C1 := combine cycle12.frame cycle38.frame
def five : Frame .C5 := cycle52.frame

theorem one_sep : one.Separated := separated1 cycle12 cycle38
theorem five_sep : five.Separated := separated5 cycle52

end Crown
