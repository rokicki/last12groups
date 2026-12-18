import Class12.Model

/-!
For a literal statement about the presented group, take all signed
words modulo the least congruence containing the free cancellations
and the three census relators. The action descends to this quotient.
-/
namespace Class12.Census
open List

inductive Letter where
  | a | b | c | A | B | C
  deriving DecidableEq

def flipLetter : Letter → Letter
  | .a => .A
  | .b => .B
  | .c => .C
  | .A => .a
  | .B => .b
  | .C => .c

abbrev Word := List Letter

inductive Equal : Word → Word → Prop where
  | refl (x) : Equal x x
  | symm {x y} : Equal x y → Equal y x
  | trans {x y z} : Equal x y → Equal y z → Equal x z
  | mul {x x' y y'} : Equal x x' → Equal y y' → Equal (x++y) (x'++y')
  | free (l) : Equal [l, flipLetter l] []
  | rel₁ : Equal [.a,.a,.a] []
  | rel₂ : Equal [.a,.b,.b] []
  | rel₃ : Equal [.a,.c,.b,.c,.c,.c] []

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
def genC := elt [.c]

theorem relators : genA*genA*genA = 1 ∧ genA*genB*genB = 1 ∧
    genA*genC*genB*genC*genC*genC = 1 :=
  ⟨Quotient.sound Equal.rel₁,Quotient.sound Equal.rel₂,Quotient.sound Equal.rel₃⟩

noncomputable def invOf {f : State → State} (h : Bijection f) (z : State) : State :=
  (h.2 z).choose

theorem inv_after {f : State → State} (h : Bijection f) (z : State) :
    invOf h (f z) = z := h.1 (h.2 (f z)).choose_spec

theorem after_inv {f : State → State} (h : Bijection f) (z : State) :
    f (invOf h z) = z := (h.2 z).choose_spec

noncomputable def act : Letter → State → State
  | .a => a
  | .b => b
  | .c => c
  | .A => invOf a_bij
  | .B => invOf b_bij
  | .C => invOf c_bij

noncomputable def readWord : Word → State → State
  | [], z => z
  | l::w, z => readWord w (act l z)

theorem read_mul (x y : Word) (z : State) :
    readWord (x++y) z = readWord y (readWord x z) := by
  induction x generalizing z with
  | nil => rfl
  | cons l x ih => exact ih _

theorem sound {x y} (h : Equal x y) (z : State) : readWord x z = readWord y z := by
  induction h generalizing z with
  | refl => rfl
  | symm _ ih => exact (ih z).symm
  | trans _ _ ih ig => exact (ih z).trans (ig z)
  | mul _ _ ih ig => rw [read_mul,read_mul,ih,ig]
  | free l =>
    cases l
    · exact inv_after a_bij z
    · exact inv_after b_bij z
    · exact inv_after c_bij z
    · exact after_inv a_bij z
    · exact after_inv b_bij z
    · exact after_inv c_bij z
  | rel₁ => exact aaa z
  | rel₂ => exact abb z
  | rel₃ => exact acbccc z

noncomputable def action : G → State → State :=
  Quotient.lift (s := census) readWord (fun _ _ h => funext (sound h))

theorem action_mul (x y : G) (z : State) : action (x*y) z = action y (action x z) :=
  Quotient.inductionOn₂ x y (fun p q => read_mul p q z)

def pow (g : G) : Nat → G
  | 0 => 1
  | n+1 => pow g n * g

instance : Pow G Nat := ⟨pow⟩

theorem action_pow (g : G) (n : Nat) (z : State) :
    action (g^n) z = power (action g) n z := by
  change action (pow g n) z = _
  induction n with
  | zero => rfl
  | succ n ih => rw [pow,action_mul,ih,power]

/-- The two witness statements in the quotient of signed words. -/
theorem distinct_powers :
    (∀ m n : Nat, (genC * genB^2)^m = (genC * genB^2)^n → m = n) ∧
    (∀ m n : Nat, (genC * genB^3)^m = (genC * genB^3)^n → m = n) := by
  constructor
  · intro m n h
    have k := congrArg (fun g => action g origin) h
    rw [action_pow,action_pow] at k
    exact orbit_injective false m n k
  · intro m n h
    have k := congrArg (fun g => action g origin) h
    rw [action_pow,action_pow] at k
    exact orbit_injective true m n k

/-- No finite list exhausts the elements of the presented group. -/
theorem infinite : ¬ ∃ l : List G, ∀ g : G, g ∈ l := by
  rintro ⟨l,h⟩
  let f : Nat → G := fun n => (genC * genB^2)^n
  have nd : ((range (l.length+1)).map f).Nodup :=
    Pairwise.map f (fun m n ne eq => ne (distinct_powers.1 m n eq)) nodup_range
  have lim := nd.length_le_of_subset (show (range (l.length+1)).map f ⊆ l from fun _ _ => h _)
  rw [length_map,length_range] at lim
  omega

end Class12.Census
