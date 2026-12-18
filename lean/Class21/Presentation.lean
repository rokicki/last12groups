import Class21.Verified

/-!
For a literal statement about the presented group, take all signed
words modulo the least congruence containing the free cancellations
and the two census relators. The action descends to this quotient.
-/
namespace Class21.Census
open List

inductive Letter where
  | a | b | A | B
  deriving DecidableEq

def flipLetter : Letter → Letter
  | .a => .A
  | .b => .B
  | .A => .a
  | .B => .b

abbrev Word := List Letter

inductive Equal : Word → Word → Prop where
  | refl (x) : Equal x x
  | symm {x y} : Equal x y → Equal y x
  | trans {x y z} : Equal x y → Equal y z → Equal x z
  | mul {x x' y y'} : Equal x x' → Equal y y' → Equal (x++y) (x'++y')
  | free (l) : Equal [l, flipLetter l] []
  | rel₁ : Equal [.a,.a,.a,.a] []
  | rel₂ : Equal [.a,.b,.a,.b,.A,.B,.B,.B] []

def census : Setoid Word where
  r := Equal
  iseqv := ⟨Equal.refl,Equal.symm,Equal.trans⟩

def G := Quotient census
def elt (w : Word) : G := Quotient.mk census w

instance : OfNat G 1 := ⟨elt []⟩
instance : Mul G := ⟨Quotient.lift₂ (s₁ := census) (s₂ := census) (fun x y => elt (x++y))
  (fun _ _ _ _ h g => Quotient.sound (Equal.mul h g))⟩

theorem elt_mul (x y : Word) : elt x * elt y = elt (x++y) := rfl

theorem mul_assoc (x y z : G) : (x*y)*z = x*(y*z) := by
  refine Quotient.inductionOn₃ x y z ?_
  intro p q r
  change elt ((p++q)++r) = elt (p++(q++r))
  rw [append_assoc]

theorem one_mul (x : G) : 1*x = x := by
  exact Quotient.inductionOn x (fun _ => rfl)

theorem mul_one (x : G) : x*1 = x := by
  refine Quotient.inductionOn x (fun w => ?_)
  change elt (w++[]) = elt w
  rw [append_nil]

theorem letter_cancel (l : Letter) : elt [l] * elt [flipLetter l] = 1 :=
  Quotient.sound (Equal.free l)

theorem inverses (x : G) : ∃ y, x*y = 1 ∧ y*x = 1 := by
  refine Quotient.inductionOn x (fun w => ?_)
  change ∃ y : G, elt w * y = 1 ∧ y * elt w = 1
  induction w with
  | nil => exact ⟨1,rfl,rfl⟩
  | cons l w ih =>
    obtain ⟨y,h,k⟩ := ih
    have rev : elt [flipLetter l] * elt [l] = 1 := by
      have f := letter_cancel (flipLetter l)
      rwa [show flipLetter (flipLetter l) = l by cases l <;> rfl] at f
    change ∃ z, (elt [l] * elt w) * z = 1 ∧ z * (elt [l] * elt w) = 1
    refine ⟨y * elt [flipLetter l],?_,?_⟩
    · rw [mul_assoc,← mul_assoc (elt w),h,one_mul,letter_cancel]
    · rw [mul_assoc,← mul_assoc (elt [flipLetter l]),rev,one_mul,k]

def genA := elt [.a]
def genB := elt [.b]
def genAi := elt [.A]
def genBi := elt [.B]

theorem relators : genA*genA*genA*genA = 1 ∧
    genA*genB*genA*genB*genAi*genBi*genBi*genBi = 1 :=
  ⟨Quotient.sound Equal.rel₁,Quotient.sound Equal.rel₂⟩

abbrev State := I × K
def letter : Letter → State → State
  | .a, (i,g) => (i+1,g)
  | .A, (i,g) => (i-1,g)
  | .b, (i,g) => (i+1,step g (pos i))
  | .B, (i,g) => (i-1,step g (neg (i-1)))

def readWord : Word → State → State
  | [], z => z
  | l::w, z => readWord w (letter l z)

theorem read_mul (x y : Word) (z : State) :
    readWord (x++y) z = readWord y (readWord x z) := by
  induction x generalizing z with
  | nil => rfl
  | cons l x ih => exact ih _

theorem indices : ∀ i : I, i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by decide

theorem sound {x y} (h : Equal x y) (z : State) : readWord x z = readWord y z := by
  induction h generalizing z with
  | refl => rfl
  | symm _ ih => exact (ih z).symm
  | trans _ _ ih ig => exact (ih z).trans (ig z)
  | mul _ _ ih ig => rw [read_mul,read_mul,ih,ig]
  | free l =>
    obtain ⟨i,g⟩ := z
    have p : i+1-1 = i := (by decide : ∀ j : I, j+1-1 = j) i
    have q : i-1+1 = i := (by decide : ∀ j : I, j-1+1 = j) i
    cases l <;> simp [flipLetter,letter,readWord,p,q]
    · exact undo g (pos i)
    · exact undo g (neg (i-1))
  | rel₁ =>
    obtain ⟨i,g⟩ := z
    rcases indices i with rfl|rfl|rfl|rfl <;> rfl
  | rel₂ =>
    obtain ⟨i,g⟩ := z
    rcases indices i with rfl|rfl|rfl|rfl
    · exact congrArg (Prod.mk (0:I)) (act_pent g 1)
    · exact congrArg (Prod.mk (1:I)) (act_pent g 2)
    · exact congrArg (Prod.mk (2:I)) (act_pent g 3)
    · exact congrArg (Prod.mk (3:I)) (act_pent g 0)

def action : G → State → State :=
  Quotient.lift (s := census) readWord (fun _ _ h => funext (sound h))

def loop : L → Word
  | (i,true) => replicate i.val .a ++ [.b] ++ replicate (i.val+1) .A
  | (i,false) => replicate (i.val+1) .a ++ [.B] ++ replicate i.val .A

theorem read_loop (g : K) (e : L) : readWord (loop e) (0,g) = (0,step g e) := by
  rcases e with ⟨i,b⟩
  rcases indices i with rfl|rfl|rfl|rfl <;> cases b <;> rfl

theorem onto (g : K) (w : List L) : readWord (w.flatMap loop) (0,g) = (0,act g w) := by
  induction w generalizing g with
  | nil => rfl
  | cons e w ih => rw [flatMap_cons,read_mul,read_loop,ih]; rfl

def image (x : G) : K := (action x (0,one)).2

theorem surjects (g : K) : ∃ x : G, image x = g := by
  refine ⟨elt ((rep g).flatMap loop),?_⟩
  change (readWord ((rep g).flatMap loop) (0,one)).2 = g
  rw [onto,act_rep]

/-- The quotient of signed words by aaaa, ababABBB and free cancellation
    cannot be exhausted by a finite list. -/
theorem infinite : ¬ ∃ l : List G, ∀ g : G, g ∈ l := by
  rintro ⟨l,h⟩
  apply unbounded (l.map image)
  intro g
  obtain ⟨x,e⟩ := surjects g
  exact mem_map.mpr ⟨x,h x,e⟩

end Class21.Census
