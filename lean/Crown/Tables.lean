import Crown.Affine
/-! Tables for the length 38 and 52 actions. Every entry is checked
by the Lean kernel. The first coordinate is taken modulo the period. -/
namespace Crown
open Col

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def a38 : Affine 38 11 where
  stride
    | x => 1
    | y => 7
    | z => 11
  table
    | x, _ => 0
    | y, k => #[0,8,2,2,9,7,2,1,8,2,1,7,0,5,10,9,6,3,0,10,2,8,8,1,3,8,9,2,8,9,3,10,5,0,1,4,7,10][k.val]!
    | z, k => #[0,9,5,6,9,0,1,6,6,9,10,10,10,9,7,0,3,1,2,6,8,1,0,8,6,5,0,0,8,7,7,7,8,10,6,3,5,4][k.val]!

def cycle38 : Cycle .C1 38 :=
  a38.checked
    (by unfold Affine.Telescopes; decide +kernel)
    (by
      intro i j
      cases i <;> cases j <;> decide +kernel)
    (by intro i; cases i <;> decide +kernel)
    (by intro s; cases s <;> decide +kernel)

def a52 : Affine 52 3 where
  stride
    | x => 1
    | y => 9
    | z => 29
  table
    | x, _ => 0
    | y, k => #[0,2,0,1,2,0,2,1,1,1,2,0,1,2,0,1,1,1,1,1,0,2,2,2,1,0,1,2,1,0,2,1,2,0,0,0,2,1,0,2,1,0,0,0,0,0,1,2,2,2,0,1][k.val]!
    | z, k => #[0,0,1,0,2,0,1,0,1,0,2,0,0,0,1,0,1,0,1,0,0,0,0,0,2,0,0,0,2,0,1,0,2,0,2,0,1,0,0,0,2,0,2,0,2,0,0,0,0,0,1,0][k.val]!

def cycle52 : Cycle .C5 52 :=
  a52.checked
    (by unfold Affine.Telescopes; decide +kernel)
    (by
      intro i j
      cases i <;> cases j <;> decide +kernel)
    (by intro i; cases i <;> decide +kernel)
    (by intro s; cases s <;> decide +kernel)

end Crown
