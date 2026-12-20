import Crown.Cycle
/-! Two coordinates suffice. A generator acts by a cyclic shift of
the first coordinate and a difference of table entries on the second. -/

namespace Crown
open Col
variable {d : Job} {m p : Nat} [NeZero m] [NeZero p]

omit [NeZero m] in
theorem fassoc (x y z : Fin m) : x+y+z = x+(y+z) := by
  apply Fin.ext
  simp only [Fin.val_add,Nat.mod_add_mod,Nat.add_mod_mod,Nat.add_assoc]

omit [NeZero m] in
theorem fmul (x y z : Fin m) : (x+y)*z = x*z+y*z := by
  apply Fin.ext
  simp only [Fin.val_add,Fin.val_mul,Nat.mod_mul_mod,Nat.add_mod_mod,
    Nat.mod_add_mod,Nat.right_distrib]

structure Affine (m p : Nat) where
  stride : Col -> Fin m
  table : Col -> Fin m -> Fin p

namespace Affine
variable (L : Affine m p)

def jump (i : Col) (k a : Fin m) := k+a*L.stride i

def move (i : Col) (a : Fin m) (r : Prod (Fin m) (Fin p)) :=
  let k := L.jump i r.1 a
  (k, r.2 + (L.table i k - L.table i r.1))

theorem zero (i) (r) : L.move i 0 r = r := by
  simp [move,jump,Fin.zero_mul,Fin.add_zero,Fin.sub_self]

def Telescopes (p : Nat) [NeZero p] : Prop :=
  forall a b c : Fin p, (b-a)+(c-b)=c-a

omit [NeZero m] in
theorem add (tel : Telescopes p) (i : Col) (a b : Fin m) (r) :
    L.move i b (L.move i a r) = L.move i (a+b) r := by
  simp only [move,jump,fmul,fassoc,tel _ _ _]

def apart : Prop :=
  forall i j : Col, i ≠ j -> forall t : Fin m, t ≠ 0 ->
    exists k : Fin m, L.table i (k+t)-L.table i k ≠ L.table j (k+t)-L.table j k

theorem sep (has : L.apart) (unit : forall i a, a * L.stride i = 0 -> a = 0)
    (i j : Col) (a b : Fin m) (ne : i ≠ j)
    (h : forall r, L.move i a r = L.move j b r) : a = 0 := by
  have eq : a*L.stride i = b*L.stride j := by
    have f := congrArg Prod.fst (h (0,0))
    simpa only [move,jump,Fin.zero_add] using f
  apply unit i
  apply Classical.byContradiction
  intro u
  obtain ⟨k,neq⟩ := has i j ne _ u
  apply neq
  have f := congrArg Prod.snd (h (k,0))
  simpa only [move,jump,Fin.zero_add,<- eq] using f

def law (d : Job) (s : Ink) (r : Prod (Fin m) (Fin p)) :=
  L.move z (res m (entry d s z))
    (L.move y (res m (entry d s y)) (L.move x (res m (entry d s x)) r))

theorem rows (basic : forall s k, L.law d s (k,0) = (k,0)) (s r) :
    L.law d s r = r := by
  rcases r with ⟨k,t⟩
  have h := congrArg (fun r : Prod (Fin m) (Fin p) => (r.1,t+r.2)) (basic s k)
  simpa only [law,move,fassoc,Fin.zero_add,Fin.add_zero] using h

def checked (tel : Telescopes p) (has : L.apart)
    (unit : forall i a, a * L.stride i = 0 -> a = 0)
    (basic : forall s k, L.law d s (k,0) = (k,0)) : Cycle d m where
  V := Prod (Fin m) (Fin p)
  run := L.move
  zero := L.zero
  add := L.add tel
  rows := L.rows basic
  sep := L.sep has unit
end Affine
end Crown
