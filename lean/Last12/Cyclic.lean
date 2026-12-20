import Crown.Bridge

/-! The two-power statement for the cyclic presentations themselves.
The letters a,b,c below stand for x,y,z. A rotation of the three
sheets places either of two different generators at the counter. -/
namespace Last12.Cyclic
open Crown Crown.Col Crown.Census Class1 Class2 Class2.Grp

def relations : Job -> Pres true
  | .C1 => [[.a,.b,.b,.b,.C,.C],[.b,.c,.c,.c,.A,.A],[.c,.a,.a,.a,.B,.B]]
  | .C5 => [[.a,.a,.b,.b,.b,.C],[.b,.b,.c,.c,.c,.A],[.c,.c,.a,.a,.a,.B]]

def letter : Col -> L true
  | x => .a
  | y => .b
  | z => .c

def gen (d : Job) (i : Col) : Group (relations d) := elt (relations d) [letter i]

def TwoPowers (d : Job) : Prop :=
  forall (i j : Col) (r s : Int), i ≠ j ->
    gen d i ** r * gen d j ** s = 1 -> r = 0 ∧ s = 0

def turn : Col -> Col -> Col
  | x, i => i
  | y, i => Crown.succ i
  | z, i => Crown.pred i

theorem choose_sheet (i j : Col) (ne : i ≠ j) :
    ∃ a, turn a i = x ∧ turn a j ≠ x := by
  refine ⟨match i with | x => x | y => z | z => y, ?_, ?_⟩
  · cases i <;> rfl
  · cases i <;> cases j <;> first | exact (ne rfl).elim | intro he; cases he

variable {d : Job} (F : Frame d)

def move (i : Col) (n : Int) : Perm F.Sheet where
  run p := (p.1,F.step p.2 (turn p.1 i) n)
  rev p := (p.1,F.step p.2 (turn p.1 i) (-n))
  undo p := by simp [F.step_add,Int.add_right_neg]
  redo p := by simp [F.step_add,Int.add_left_neg]

theorem move_add (i : Col) (m n : Int) : move F i m * move F i n = move F i (m+n) := by
  apply Perm.same
  intro p
  simp [Perm.run_mul,move,F.step_add]

theorem move_inv (i : Col) (n : Int) : ~(move F i n) = move F i (-n) :=
  Perm.same (fun _ => rfl)

theorem move_zero (i : Col) : move F i 0 = 1 := by
  apply Perm.same
  intro p
  simp [Perm.run_one,move]

theorem move_power (i : Col) (n : Int) : move F i 1 ** n = move F i n := by
  induction n using intSteps with
  | base => rw [zzero,move_zero]
  | pos n ih => rw [zstep,ih,move_add,Int.add_comm]
  | neg n ih => rw [zpred,ih,move_inv,move_add,Int.add_comm,Int.sub_eq_add_neg]

theorem move_law (i : Col) :
    move F i (first d) * move F (Crown.succ i) 3 * move F (Crown.pred i) (last d) = 1 := by
  apply Perm.same
  rintro ⟨a,p⟩
  cases a <;> cases i <;> exact congrArg (Prod.mk _) (F.step_law p _)

theorem still (p : F.Point) (j : Col) (n : Int) (hj : j ≠ x)
    (h : F.go p.1 j n = p.1) : F.step p j n = p := by
  have f : Frame.fee j n = 0 := by cases j <;> first | exact (hj rfl).elim | rfl
  simp only [Frame.step,h,F.push_push,f,Int.zero_add,F.home]

theorem first_zero (sep : F.Separated) (ok : F.Consistent)
    (i j : Col) (r s : Int) (ne : i ≠ j) (h : move F i r = move F j s) : r = 0 := by
  obtain ⟨a,hi,hj⟩ := choose_sheet i j ne
  let p : F.Point := (F.unit,F.put [] 0)
  have t := congrArg (fun k => (k.run (a,p)).2) h
  change F.step p (turn a i) r = F.step p (turn a j) s at t
  rw [hi] at t
  have same : F.go p.1 (turn a j) s = F.go p.1 x r := congrArg Prod.fst t.symm
  have loop := sep.different _ _ _ _ _ hj same
  rw [still F p _ s hj loop] at t
  have eq := congrArg Prod.snd t
  change F.push (F.push (F.put [] 0) [] r) [] 0 = F.put [] 0 at eq
  rw [F.push_nil] at eq
  change F.put [] (0+r) = F.put [] 0 at eq
  simpa using F.distinguish ok _ _ eq

def modelLetters := triple (move F x 1) (move F y 1) (move F z 1)

theorem model : Model (relations d) (modelLetters F) := by
  refine ⟨bar_triple _ _ _, ?_⟩
  intro w hw
  have rot (i : Col) :
      move F i 1 ** (first d) * move F (Crown.succ i) 1 ** 3 *
        move F (Crown.pred i) 1 ** (last d) = 1 := by
    rw [move_power,move_power,move_power,move_law]
  have one (a : Perm F.Sheet) : a ** 1 = a := zone a
  have two (a : Perm F.Sheet) : a ** 2 = a ^ 2 := rfl
  have three (a : Perm F.Sheet) : a ** 3 = a ^ 3 := rfl
  have n1 (a : Perm F.Sheet) : a ** (-1) = ~(a ^ 1) := rfl
  have n2 (a : Perm F.Sheet) : a ** (-2) = ~(a ^ 2) := rfl
  have hx := rot x
  have hy := rot y
  have hz := rot z
  cases d <;> simp only [relations,List.mem_cons,List.not_mem_nil,or_false] at hw <;>
    rcases hw with rfl | rfl | rfl
  all_goals
    simp only [Census.read,modelLetters,triple,Crown.succ,Crown.pred,first,last,
      one,two,three,n1,n2,pow_succ,pow_zero,mul_one,inv_product,assoc] at hx hy hz ⊢
    assumption

abbrev rep := image (relations d) (modelLetters F) (model F)

theorem rep_inv (u : Group (relations d)) : rep F (~u) = ~(rep F u) := by
  apply eq_inv
  unfold rep
  rw [← image_mul,inv_mul]
  rfl

theorem rep_power (i : Col) (r : Int) : rep F (gen d i ** r) = move F i r := by
  have single : modelLetters F (letter i) = move F i 1 := by cases i <;> rfl
  have power (n : Nat) : rep F (gen d i ^ n) = move F i 1 ^ n := by
    rw [← single]
    exact image_pow _ _ _ _ _
  rw [← move_power]
  cases r with
  | ofNat n => exact power n
  | negSucc n => exact (rep_inv F _).trans (congrArg Inv.inv (power (n+1)))

theorem two_powers (sep : F.Separated) (ok : F.Consistent) : TwoPowers d := by
  intro i j r s ne h
  have e := congrArg (rep F) (eq_inv h)
  rw [rep_inv,rep_power,rep_power,move_inv] at e
  have hr := first_zero F sep ok i j r (-s) ne e
  have hs := first_zero F sep ok j i (-s) r (Ne.symm ne) e.symm
  exact ⟨hr,by omega⟩

#print axioms two_powers

end Last12.Cyclic
