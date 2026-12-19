import Std
/-!
A simultaneous comparison of several potential inequalities.
Each byte records one distance, using only its low five bits.
The high bit of 128 + w + b - a tests a <= w+b. There is no carry.
This proof is independent of the number of columns in the certificate.
-/
namespace Class21.Packed

def stripe (n x : Nat) := ((256^n-1)/255)*x
theorem stripe_step (n x : Nat) :
    stripe (n+1) x = x + 256 * stripe n x := by
  unfold stripe
  have k : 256^n = 1 + 255*((256^n-1)/255) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Nat.pow_succ]; omega
  rw [Nat.pow_succ]
  have m : (256^n*256-1)/255 = 1+256*((256^n-1)/255) := by omega
  rw [m,Nat.add_mul,Nat.one_mul,Nat.mul_assoc]

def take5 (a k : Nat) : Nat := (a >>> (8*k)) % 32

def check (n a b w : Nat) : Bool :=
  let mask := stripe n 31
  let highs := stripe n 128
  let z := ((a &&& mask) ^^^ mask) + (b &&& mask) + stripe n (97+w)
  (z &&& highs) == highs

private theorem loAnd (a b : Nat) : (a &&& b) % 256 = a % 256 &&& b % 256 :=
  Nat.and_mod_two_pow (n:=8)
private theorem loXor (a b : Nat) : (a ^^^ b) % 256 = a % 256 ^^^ b % 256 :=
  Nat.xor_mod_two_pow (n:=8)
private theorem hiAnd (a b : Nat) : (a &&& b) / 256 = a / 256 &&& b / 256 := by
  simpa only [Nat.shiftRight_eq_div_pow] using Nat.shiftRight_and_distrib (i:=8) (a:=a) (b:=b)
private theorem hiXor (a b : Nat) : (a ^^^ b) / 256 = a / 256 ^^^ b / 256 := by
  simpa only [Nat.shiftRight_eq_div_pow] using Nat.shiftRight_xor_distrib (i:=8) (a:=a) (b:=b)

theorem low (n a : Nat) : (a &&& stripe (n+1) 31) % 256 = a % 32 := by
  rw [loAnd,stripe_step,show (31 + 256 * stripe n 31)%256 = 31 by omega]
  rw [show 31 = 2^5-1 from rfl,Nat.and_two_pow_sub_one_eq_mod]
  change _ % 32 = _
  omega

theorem low_flip (n a : Nat) :
    ((a &&& stripe (n+1) 31) ^^^ stripe (n+1) 31) % 256 = 31 - a%32 := by
  rw [loXor,low,stripe_step,show (31 + 256 * stripe n 31)%256 = 31 by omega]
  exact (by decide : ∀ i : Fin 32, i.val ^^^ 31 = 31 - i.val) ⟨a%32,by omega⟩

theorem high (n a : Nat) : (a &&& stripe (n+1) 31) / 256 = a / 256 &&& stripe n 31 := by
  rw [hiAnd,stripe_step,show (31 + 256 * stripe n 31)/256 = stripe n 31 by omega]

theorem high_flip (n a : Nat) :
    ((a &&& stripe (n+1) 31) ^^^ stripe (n+1) 31) / 256 =
      (a / 256 &&& stripe n 31) ^^^ stripe n 31 := by
  rw [hiXor,high,stripe_step,show (31 + 256 * stripe n 31)/256 = stripe n 31 by omega]

theorem low_flag (x : Nat) (h : x < 256) (e : x &&& 128 = 128) : 128 ≤ x :=
  (by decide +kernel : ∀ i : Fin 256, i.val &&& 128 = 128 → 128 ≤ i.val) ⟨x,h⟩ e

theorem check_step (n a b w : Nat) (hw : w ≤ 32) (h : check (n+1) a b w) :
    a%32 ≤ w + b%32 ∧ check n (a/256) (b/256) w := by
  let p := (a &&& stripe (n+1) 31) ^^^ stripe (n+1) 31
  let q := b &&& stripe (n+1) 31
  let z := p + q + stripe (n+1) (97+w)
  have m : p%256 = 31 - a%32 := low_flip n a
  have l : q%256 = b%32 := low n b
  have lo : z%256 = 31 - a%32 + b%32 + (97+w) := by
    unfold z; rw [stripe_step]; omega
  have hi : z/256 = p/256+q/256+stripe n (97+w) := by
    unfold z; rw [stripe_step]; omega
  have v : z &&& stripe (n+1) 128 = stripe (n+1) 128 := beq_iff_eq.mp h
  constructor
  · have e := congrArg (· % 256) v
    simp only [loAnd,stripe_step,show (128 + 256 * stripe n 128)%256 = 128 by omega] at e
    have g := low_flag _ (Nat.mod_lt z (by decide)) e
    omega
  · have e := congrArg (· / 256) v
    simp only [hiAnd,stripe_step,show (128 + 256 * stripe n 128)/256 = stripe n 128 by omega] at e
    rw [hi,show p/256 = _ from high_flip n a,show q/256 = _ from high n b] at e
    exact beq_iff_eq.mpr e

theorem check_sound {n a b w : Nat} (hw : w ≤ 32) (h : check n a b w)
    (k : Nat) (hk : k < n) : take5 a k ≤ w + take5 b k := by
  induction k generalizing n a b with
  | zero =>
    cases n with
    | zero => omega
    | succ n =>
      simpa [take5] using (check_step n a b w hw h).1
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      have m := ih (check_step n a b w hw h).2 (by omega)
      have e (x : Nat) : take5 x (k+1) = take5 (x/256) k := by
        unfold take5
        rw [show 8*(k+1) = 8+8*k by omega,Nat.shiftRight_add,Nat.shiftRight_eq_div_pow x 8]
      rw [e,e]
      exact m

end Class21.Packed
