import Class2.Group

/-! Integer powers for the group interface shared with the class 2 files. -/
namespace Class1
open Class2 Grp
variable {G : Type u} [Grp G]

def zp (g : G) : Int -> G
  | .ofNat n => g ^ n
  | .negSucc n => ~(g^(n+1))

infixr:77 " ** " => zp

theorem zzero (g : G) : g ** 0 = 1 := rfl
theorem zone (g : G) : g ** 1 = g := by
  change g ^ 1 = g
  word

theorem zstep (g : G) (n : Int) : g ** (n+1) = g * g ** n := by
  cases n with
  | ofNat i => rfl
  | negSucc i =>
    cases i with
    | zero =>
      change 1 = g * ~(g ^ 1)
      word
    | succ j =>
      change ~(g ^ (j+1)) = g * ~(g ^ (j+2))
      have h : g ^ (j+2) = g^(j+1) * g := by
        rw [pow_succ g (j+1)]
        exact fix_iff.mp (by rw [act_pow, act_self])
      rw [h, inv_product, act_inv]

theorem zpred (g : G) (n : Int) : g ** (n-1) = ~g * g ** n := by
  have h := zstep g (n-1)
  rw [show n-1+1 = n by omega] at h
  rw [h,inv_act]

theorem intSteps (P : Int -> Prop) (base : P 0)
    (pos : forall i, P i -> P (i+1)) (neg : forall i, P i -> P (i-1))
    (n : Int) : P n := by
  cases n with
  | ofNat i =>
    induction i with
    | zero => exact base
    | succ i ih => exact pos (Int.ofNat i) ih
  | negSucc i =>
    induction i with
    | zero => exact neg 0 base
    | succ i ih => exact neg (Int.negSucc i) ih

theorem zadd (g : G) (m n : Int) : g ** (m+n) = g ** m * g ** n := by
  induction m using intSteps with
  | base => rw [Int.zero_add,zzero,one_mul]
  | pos i ih => rw [show i+1+n=i+n+1 by omega,zstep,ih,zstep,assoc]
  | neg i ih => rw [show i-1+n=i+n-1 by omega,zpred,ih,zpred,assoc]

theorem zneg (g : G) (i : Int) : g ** (-i) = ~(g ** i) := by
  apply eq_inv
  rw [<- zadd, Int.add_left_neg, zzero]

theorem zmul (g : G) (i j : Int) : (g ** i) ** j = g ** (i*j) := by
  induction j using intSteps with
  | base => rw [Int.mul_zero,zzero,zzero]
  | pos l ih => rw [zstep,ih,<- zadd,Int.mul_add,Int.mul_one,Int.add_comm i]
  | neg l ih => rw [zpred,ih,<-zneg,<- zadd,Int.mul_sub,Int.mul_one];congr 1;omega

theorem zact (g h : G) (n : Int) : g @> (h ** n) = (g @> h) ** n := by
  induction n using intSteps with
  | base => rw [zzero,zzero,act_one]
  | pos i ih => rw [zstep,zstep,act_mul,ih]
  | neg i ih => rw [zpred,zpred,act_mul,act_rev,ih]

theorem zfix (g : G) (n : Int) : (g ** n) @> g = g := by
  apply fix_iff.mpr
  calc
    _ = g ** n * g ** 1 := by rw [zone]
    _ = g ** 1 * g ** n := by rw [<-zadd,<-zadd,Int.add_comm]
    _ = _ := by rw [zone]

end Class1
