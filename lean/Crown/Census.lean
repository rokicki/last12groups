import Crown.Perm

/-! Literal signed words. The Boolean index says whether there is
a third generator. The quotient uses exactly the specified relators,
free cancellation and congruence. -/

namespace Crown.Census
open Class2 Grp

inductive L : Bool -> Type where
  | a {t} : L t
  | b {t} : L t
  | c : L true
  | A {t} : L t
  | B {t} : L t
  | C : L true

variable {t : Bool}

def bar : L t -> L t
  | .a => .A
  | .b => .B
  | .c => .C
  | .A => .a
  | .B => .b
  | .C => .c

@[simp] theorem bar_bar (u : L t) : bar (bar u) = u := by cases u <;> rfl

abbrev Word (n : Bool) := List (L n)
abbrev Pres (n : Bool) := List (Word n)

def row2882 : Pres false := [[.a,.a,.a],[.a,.b,.a,.b,.b,.b,.a,.B,.B]]
def row2895 : Pres false := [[.a,.a,.a],[.a,.b,.a,.B,.B,.a,.B,.B,.B]]
def row27490 : Pres true := [[.a,.a,.a],[.a,.b,.b],[.a,.c,.B,.C,.C,.C]]
def row34884 : Pres true := [[.a,.a,.a],[.a,.b,.b,.c],[.a,.B,.C,.b,.C]]
def row34888 : Pres true := [[.a,.a,.a],[.a,.b,.b,.c],[.a,.B,.C,.C,.b]]

inductive Equal (R : Pres t) : Word t -> Word t -> Prop where
  | refl (w) : Equal R w w
  | symm {x y} : Equal R x y -> Equal R y x
  | trans {x y z} : Equal R x y -> Equal R y z -> Equal R x z
  | mul {x x' y y'} : Equal R x x' -> Equal R y y' -> Equal R (x++y) (x'++y')
  | free (l) : Equal R [l,bar l] []
  | law (r) : r ∈ R -> Equal R r []

variable (R : Pres t)

def congruence : Setoid (Word t) where
  r := Equal R
  iseqv := ⟨Equal.refl,Equal.symm,Equal.trans⟩

def Group := Quotient (congruence R)
def elt (s : Word t) : Group R := Quotient.mk (congruence R) s
instance : OfNat (Group R) 1 := ⟨elt R []⟩
instance : Mul (Group R) := ⟨Quotient.lift₂ (s₁ := congruence R) (s₂ := congruence R)
  (fun x y => elt R (x++y)) (fun _ _ _ _ h k => Quotient.sound (Equal.mul h k))⟩

def backwards (v : Word t) : Word t := v.reverse.map bar

theorem reverse_cancel (v : Word t) : Equal R (v ++ backwards v) [] := by
  induction v with
  | nil => exact .refl _
  | cons x v ih =>
    have e := Equal.mul (Equal.refl (R:=R) [x]) (Equal.mul ih (Equal.refl [bar x]))
    refine Equal.trans ?_ (Equal.free x)
    simpa [backwards] using e

theorem inverse (u : Group R) : exists v : Group R, u*v = 1 /\ v*u = 1 := by
  refine Quotient.inductionOn u ?_
  intro w
  refine ⟨elt R (backwards w), Quotient.sound (reverse_cancel R w),?_⟩
  have h : backwards (backwards w) = w := by
    simp [backwards,Function.comp_def]
  have k := reverse_cancel R (backwards w)
  rw [h] at k
  exact Quotient.sound k

noncomputable instance : Inv (Group R) := ⟨fun a => Classical.choose (inverse R a)⟩
noncomputable instance : Grp (Group R) where
  assoc a b c := by
    refine Quotient.inductionOn₃ a b c ?_
    intro x y z
    change elt R ((x++y)++z) = elt R (x++(y++z))
    rw [List.append_assoc]
  one_mul a := Quotient.inductionOn a (fun _ => rfl)
  mul_one a := by
    refine Quotient.inductionOn a ?_
    intro w
    change elt R (w++[]) = elt R w
    rw [List.append_nil]
  inv_mul a := (Classical.choose_spec (inverse R a)).2
  mul_inv a := (Classical.choose_spec (inverse R a)).1

variable {G : Type} [Grp G] (f : L t -> G)
def read : Word t -> G
  | [] => 1
  | e::w => f e * read w

theorem read_mul (u v : Word t) : read f (u++v) = read f u * read f v := by
  induction u with
  | nil => exact (one_mul _).symm
  | cons u w h => simp only [List.cons_append,read,h,assoc]

structure Model : Prop where
  rev : forall e, f (bar e) = ~(f e)
  laws : forall r, r ∈ R -> read f r = 1

theorem sound (h : Model R f) {a b} (p : Equal R a b) : read f a = read f b := by
  induction p with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih jh => exact ih.trans jh
  | mul _ _ ih jh => rw [read_mul,read_mul,ih,jh]
  | free l => simp only [read,h.rev,mul_one,mul_inv]
  | law _ hr => exact h.laws _ hr

def image (h : Model R f) : Group R -> G :=
  Quotient.lift (s := congruence R) (read f) (fun _ _ e => sound R f h e)

theorem image_mul (h : Model R f) (p q : Group R) :
    image R f h (p*q) = image R f h p * image R f h q :=
  by
    refine Quotient.inductionOn₂ p q ?_
    intro x y
    exact read_mul f x y

theorem image_pow (h : Model R f) (l : L t) (n : Nat) :
    image R f h ((elt R [l])^n) = f l ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ,pow_succ,image_mul,ih]
    have e : image R f h (elt R [l]) = f l := mul_one _
    rw [e]

def Distinct (l : L t) : Prop :=
  forall m n : Nat, (elt R [l])^m = (elt R [l])^n -> m=n

theorem by_model (h : Model R f) (l : L t)
    (k : forall m n : Nat, f l ^ m = f l ^ n -> m=n) : Distinct R l := by
  intro m n eq
  have q := congrArg (image R f h) eq
  rw [image_pow,image_pow] at q
  exact k m n q

def Infinite : Prop := Not (exists a : List (Group R), forall g, g ∈ a)

theorem infinite {l : L t} (p : Distinct R l) : Infinite R := by
  rintro ⟨a,h⟩
  let b : Nat -> Group R := fun n => (elt R [l])^n
  have nd : ((List.range (a.length+1)).map b).Nodup :=
    List.Pairwise.map b (fun m n ne eq => ne (p m n eq)) List.nodup_range
  have lim := nd.length_le_of_subset (show (List.range (a.length+1)).map b ⊆ a from fun _ _ => h _)
  rw [List.length_map,List.length_range] at lim
  omega

end Crown.Census
