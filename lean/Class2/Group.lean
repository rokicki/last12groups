import Std

/-!
An elementary group interface for the class 2 proofs.
The arguments work in any group. No decision procedure for the presented
group or external proof certificate is assumed.
-/
namespace Class2

class Grp (G : Type u) extends Mul G, OfNat G 1, Inv G where
  assoc (a b c : G) : a * b * c = a * (b * c)
  one_mul (a : G) : 1 * a = a
  mul_one (a : G) : a * 1 = a
  inv_mul (a : G) : Inv.inv a * a = 1
  mul_inv (a : G) : a * Inv.inv a = 1

open Grp
prefix:max "~" => Inv.inv

variable {G : Type u} [Grp G]

def power (x : G) : Nat -> G
  | 0 => 1
  | n+1 => x * power x n

instance : Pow G Nat := Pow.mk power

theorem pow_zero (a : G) : a^0 = 1 := rfl
theorem pow_succ (a : G) (n : Nat) : a^(n+1) = a * a^n := rfl

theorem inv_act (a b : G) : ~a * (a * b) = b := by
  rw [<- assoc, inv_mul, one_mul]

theorem act_inv (a b : G) : a * (~a * b) = b := by
  rw [<- assoc, mul_inv, one_mul]

theorem cancel_left {a b c : G} (h : a * b = a * c) : b = c := by
  rw [<- inv_act a b, h, inv_act]

theorem eq_inv {a b : G} (h : a * b = 1) : a = ~b := by
  rw [<- mul_one a, <- mul_inv b, <- assoc, h, one_mul]

theorem inv_inv (a : G) : ~(~a) = a := (eq_inv (mul_inv a)).symm

theorem inv_one : ~(1 : G) = 1 := (eq_inv (one_mul (1 : G))).symm

theorem inv_product (a b : G) : ~(a * b) = ~b * ~a := by
  symm
  apply eq_inv
  rw [assoc, inv_act, inv_mul]

def act (a b : G) := a * b * ~a
infixr:69 " @> " => act
def comm (a b : G) := a * b * ~a * ~b

macro "word" : tactic => `(tactic|
  simp only [comm, act, inv_product, inv_inv, inv_one, pow_succ, pow_zero,
    Grp.assoc, Grp.one_mul, Grp.mul_one, Grp.inv_mul, Grp.mul_inv, inv_act, act_inv])

theorem act_mul (a b c : G) : a @> (b * c) = (a @> b) * (a @> c) := by word
theorem mul_act (a b c : G) : (a * b) @> c = a @> b @> c := by word
theorem act_one (a : G) : a @> 1 = 1 := by word
theorem one_act (a : G) : (1:G) @> a = a := by word
theorem act_back (a b : G) : a @> ~a @> b = b := by word
theorem back_act (a b : G) : ~a @> a @> b = b := by word
theorem act_self (a : G) : a @> a = a := by word
theorem act_rev (a b : G) : a @> (~b) = ~(a @> b) := by word
theorem act_solve {a b c : G} (h : a @> b = c) : ~a @> c = b := by
  rw [<- h, back_act]
theorem act_cancel {a b c : G} (h : a @> b = a @> c) : b = c := by
  rw [<- back_act a b, h, back_act]

theorem fix_iff {a b : G} : a @> b = b <-> a * b = b * a := by
  constructor
  next =>
    intro h
    have hx := congrArg (fun v => v * a) h
    simpa only [act, assoc, inv_mul, mul_one] using hx
  next =>
    intro h
    unfold act
    rw [h, assoc, mul_inv, mul_one]

theorem fix_symm {a b : G} (h : a @> b = b) : b @> a = a :=
  fix_iff.mpr (fix_iff.mp h).symm

theorem fixed_self_inv {a : G} (h : a^2 = 1) : ~a = a := by
  apply Eq.symm
  apply eq_inv
  simpa only [pow_succ, pow_zero, mul_one] using h

theorem act_pow (g v : G) (n : Nat) : g @> (v^n) = (g @> v)^n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, act_one]
  | succ n ih => rw [pow_succ, pow_succ, act_mul, ih]

theorem rotate {a b : G} {n : Nat} (h : (a * b)^n = 1) : (b * a)^n = 1 := by
  have k : b @> (a*b) = b*a := by word
  rw [<- k, <- act_pow, h, act_one]

theorem power_inv (a : G) (n : Nat) : (~a)^n = ~(a^n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero, inv_one]
  | succ n ih =>
    have k : a * a^n = a^n * a := by
      apply fix_iff.mp
      rw [act_pow, act_self]
    rw [pow_succ, pow_succ, ih, k, inv_product]

theorem power_rev {a : G} {n : Nat} (h : a^n = 1) : (~a)^n = 1 := by
  rw [power_inv, h, inv_one]

theorem pow_of_conj (g : G) {v : G} {n : Nat} (h : v^n = 1) : (g @> v)^n = 1 := by
  rw [<- act_pow, h, act_one]

theorem sq {a : G} (h : a^2 = 1) : a * a = 1 := by
  simpa only [pow_succ,pow_zero,mul_one] using h

theorem sq_left {a : G} (h : a^2 = 1) (v : G) : a * (a * v) = v := by
  rw [<- assoc, sq h, one_mul]

theorem sq_comm {a b : G} (ha : a^2 = 1) (hb : b^2 = 1)
    (h : (a*b)^2 = 1) : a*b = b*a := by
  have i := fixed_self_inv h
  rw [inv_product, fixed_self_inv ha, fixed_self_inv hb] at i
  exact i.symm

theorem two_three {a : G} (h : a^2 = 1) (k : a^3 = 1) : a = 1 := by
  rw [pow_succ, h, mul_one] at k
  exact k

end Class2
