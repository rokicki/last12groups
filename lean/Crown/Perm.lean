import Crown.Action
import Class1.Powers

/-! Bijections with multiplication in the order of a right action. -/
namespace Crown
open Class2 Grp Class1

structure Perm (V : Type) where
  run : V -> V
  rev : V -> V
  undo : forall i, rev (run i) = i
  redo : forall i, run (rev i) = i

namespace Perm
variable {V : Type}

theorem same {a b : Perm V} (h : forall i, a.run i = b.run i) : a=b := by
  have k : a.rev = b.rev := by
    funext i
    have t := a.undo (b.rev i)
    rwa [h,b.redo] at t
  cases a; cases b
  cases funext h; cases k
  rfl

instance : Mul (Perm V) where
  mul a b :=
    {run := fun t => b.run (a.run t)
     rev := fun t => a.rev (b.rev t)
     undo := fun i => by rw [b.undo,a.undo]
     redo := fun i => by rw [a.redo,b.redo]}
instance : OfNat (Perm V) 1 where
  ofNat := {run:=id, rev:=id, undo:=fun _ => rfl, redo:=fun _ => rfl}
instance : Inv (Perm V) where
  inv a := {run:=a.rev, rev:=a.run, undo:=a.redo, redo:=a.undo}
instance : Grp (Perm V) where
  assoc _ _ _ := same (fun _ => rfl)
  one_mul _ := same (fun _ => rfl)
  mul_one _ := same (fun _ => rfl)
  inv_mul a := same a.redo
  mul_inv a := same a.undo

theorem run_mul (a b : Perm V) (i : V) : (a*b).run i = b.run (a.run i) := rfl
theorem run_one (i : V) : (1 : Perm V).run i = i := rfl
theorem run_inv (a : Perm V) (i : V) : (~a).run i = a.rev i := rfl
end Perm

namespace Frame
open Col Perm
variable {d : Job} (F : Frame d)

abbrev Sheet := Prod Col F.Point

def shift : Perm F.Sheet where
  run p := (succ p.1,p.2)
  rev p := (pred p.1,p.2)
  undo p := by simp
  redo p := by simp

def along (n : Int) : Perm F.Sheet where
  run p := (p.1,F.step p.2 p.1 n)
  rev p := (p.1,F.step p.2 p.1 (-n))
  undo p := by simp [F.step_add,Int.add_right_neg]
  redo p := by simp [F.step_add,Int.add_left_neg]

theorem shift_cube : F.shift^3 = 1 := by
  apply same
  rintro ⟨a,p⟩
  cases a <;> rfl

theorem al_add (m n : Int) : F.along m * F.along n = F.along (m+n) := by
  apply same
  intro i
  simp [run_mul,along,F.step_add]

@[simp] theorem al_zero : F.along 0 = 1 := by
  apply same
  intro i
  simp [run_one,along]

theorem al_inv (n : Int) : ~(F.along n) = F.along (-n) := by
  apply same
  intro i
  rfl

theorem al_pow (i : Int) (n : Nat) : F.along i ^ n = F.along (n*i) := by
  induction n with
  | zero => simp [pow_zero]
  | succ n ih =>
    rw [pow_succ,ih,al_add,Int.natCast_succ,Int.add_mul,Int.one_mul,Int.add_comm]

theorem shift_word :
    F.shift * F.along (first d) * F.shift * F.along 3 * F.shift * F.along (last d) = 1 := by
  apply same
  rintro ⟨a,p⟩
  cases a
  · exact congrArg (Prod.mk x) (F.step_law p y)
  · exact congrArg (Prod.mk y) (F.step_law p z)
  · exact congrArg (Prod.mk z) (F.step_law p x)

theorem orbit (ok : F.Consistent) (i : Int) (hi : i = 1 \/ i = -1)
    (m n : Nat) (h : (F.along i)^m = (F.along i)^n) : m=n := by
  rw [al_pow,al_pow] at h
  have q := congrArg (fun a => (a.run (x,F.unit,F.put [] 0)).2.2) h
  change F.push (F.push (F.put [] 0) [] (m*i)) [] 0 =
    F.push (F.push (F.put [] 0) [] (n*i)) [] 0 at q
  rw [push_nil,push_nil] at q
  change F.put [] (0+m*i) = F.put [] (0+n*i) at q
  have e := F.distinguish ok _ _ q
  rcases hi with rfl|rfl <;> simp at e <;> omega

end Frame
end Crown
