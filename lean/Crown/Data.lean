import Class21.Word

/-! The two cyclic presentations and their triangular words.
The frame records a permutation action of the cyclic presentation.
The three coordinates of a row give the powers at the three corners.
-/

namespace Crown

inductive Col where
  | x | y | z
  deriving DecidableEq, Repr

inductive Ink where
  | o | i | j | k
  deriving DecidableEq, Repr

inductive Job where
  | C1 | C5
  deriving DecidableEq, Repr

open Col Job

def succ : Col -> Col
  | x => y
  | y => z
  | z => x

def pred : Col -> Col
  | x => z
  | y => x
  | z => y

@[simp] theorem pred_succ (a : Col) : pred (succ a) = a := by cases a <;> rfl
@[simp] theorem succ_pred (a : Col) : succ (pred a) = a := by cases a <;> rfl
@[simp] theorem succ_succ (a : Col) : succ (succ a) = pred a := by cases a <;> rfl
@[simp] theorem pred_pred (a : Col) : pred (pred a) = succ a := by cases a <;> rfl

def first : Job -> Int
  | C1 => 1
  | C5 => 2

def last : Job -> Int
  | C1 => -2
  | C5 => -1

def entry (d : Job) : Ink -> Col -> Int
  | .o, _ => 0
  | .i, x | .j, y | .k, z => first d
  | .i, y | .j, z | .k, x => 3
  | .i, z | .j, x | .k, y => last d

structure Frame (d : Job) where
  G : Type
  unit : G
  go : G -> Col -> Int -> G
  zero : forall g a, go g a 0 = g
  add : forall g a m n, go (go g a m) a n = go g a (m+n)
  row : forall g s, go (go (go g x (entry d s x)) y (entry d s y)) z (entry d s z) = g

namespace Frame
variable {d : Job} (F : Frame d)

abbrev Edge := Prod Col F.G

/-- Each letter goes from its named color to the next color. -/
def face (g : F.G) (s : Ink) : List F.Edge :=
  let h := F.go g y (entry d s y)
  [(x,g), (y,h), (z,F.go h z (entry d s z))]

def zeroWord (g : F.G) : List F.Edge := [(x,g),(y,g),(z,g)]

@[simp] theorem emptyFace (g : F.G) : F.face g .o = F.zeroWord g := by
  simp only [face,entry,F.zero,zeroWord]

/-- The only rotations needed are rotations of the empty triangle. -/
inductive Laws : Class21.Rules F.Edge
  | disk (g : F.G) (s : Ink) : Laws (F.face g s) (entry d s x)
  | yz (g : F.G) : Laws [(y,g),(z,g),(x,g)] 0
  | zx (g : F.G) : Laws [(z,g),(x,g),(y,g)] 0

abbrev Same := Class21.Join F.Laws
def Consistent : Prop := forall n, F.Same [] [] n -> n = 0

end Frame
end Crown
