import Std

/-!
Finite lists of labelled edges. A face is always stored in positive order.
The parity condition in Exact is a purely combinatorial replacement for
the planar-map part of the van Kampen lemma.
-/
namespace Class12
open List

abbrev L := Fin 24
abbrev D := L × Nat
abbrev Row := List D
abbrev Rows := List Row
abbrev Paint := D → Bool
def inc (x : L) (n : Nat) : L := ⟨(x.val+n)%24, Nat.mod_lt _ (by decide)⟩
def rel (t : L) : List L := [t, inc t 1, inc t 2, inc t 19]
def word (q n : Nat) : List L := (List.range n).map (fun j => inc 0 (j*(1+4*q)))

def roll {α} : List α → List α
  | [] => []
  | x :: xs => xs ++ [x]

theorem roll_perm {α} (l : List α) : (roll l).Perm l := by
  cases l with
  | nil => exact .nil
  | cons x xs => exact perm_append_comm (l₁ := xs) (l₂ := [x])

@[simp] theorem roll_map {α β} (l : List α) (f : α → β) :
    roll (l.map f) = (roll l).map f := by cases l <;> simp [roll]

def par (X : Paint) : Row → Bool
  | [] => false
  | a::l => X a ^^ par X l

theorem par_perm {u v : Row} (h : u.Perm v) (X : Paint) :
    par X u = par X v := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [par, ih]
  | swap x y l => simp only [par]; cases X x <;> cases X y <;> simp
  | trans _ _ h g => exact h.trans g

@[simp] theorem par_append (X : Paint) (l r : Row) :
    par X (l++r) = (par X l ^^ par X r) := by
  induction l <;> simp [par, *]

theorem par_agree {X Y : Paint} {l : Row} (eq : ∀ a ∈ l, X a = Y a) :
    par X l = par Y l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [par, eq a (by simp), ih (fun b hb => eq b (by simp [hb]))]

theorem par_xor (X Y : Paint) (l : Row) :
    par (fun d => X d ^^ Y d) l = (par X l ^^ par Y l) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [par, ih]
    cases X a <;> cases Y a <;> cases par X l <;> cases par Y l <;> rfl

def Integral (X V : Paint) (l : Row) : Prop :=
  (roll l).map V = l.map (fun e => V e ^^ X e)

def Exact (P Q : Rows) : Prop :=
  ∀ X : Paint, (∀ r ∈ P, par X r = false) → (∀ r ∈ Q, par X r = false) →
    ∃ V : Paint, (∀ r ∈ P, Integral X V r) ∧ (∀ r ∈ Q, Integral X V r)

def Square (r : Row) : Prop := ∃ t, r.map Prod.fst = rel t

structure Diagram (W : List L) (P Q : Rows) (B : Row) : Prop where
  pos : ∀ r ∈ P, Square r
  neg : ∀ r ∈ Q, Square r
  rim : B.map Prod.fst = W
  pair : P.flatten.Perm (B ++ Q.flatten)
  distinct : P.flatten.Nodup
  planar : Exact P (B :: Q)

def NoFold (P Q : Rows) : Prop :=
  ∀ p ∈ P, ∀ q ∈ Q, ∀ e ∈ p, e ∈ q → p.map Prod.fst ≠ q.map Prod.fst

theorem square_form {r : Row} (sq : Square r) :
    ∃ a b c d : D, r = [a,b,c,d] ∧ b.1 = inc a.1 1 ∧
                 c.1 = inc a.1 2 ∧ d.1 = inc a.1 19 := by
  rcases sq with ⟨t, h⟩
  simp only [rel] at h
  obtain _|⟨a, _|⟨b, _|⟨c, _|⟨d, _|⟨x, xs⟩⟩⟩⟩⟩ := r <;> simp at h
  exact ⟨a,b,c,d,rfl,by rw [h.1]; exact h.2⟩

theorem permNat {α} {s t : List α} (p : s.Perm t) (f : α → Nat) :
    (s.map f).sum = (t.map f).sum := by
  induction p <;> simp [*, Nat.add_left_comm]

theorem nodup_cons_parts {r : Row} {p : Rows} (h : (r::p : Rows).flatten.Nodup) :
    r.Nodup ∧ p.flatten.Nodup ∧ ∀ a ∈ r, a ∉ p.flatten := by
  rw [flatten_cons, nodup_append] at h
  exact ⟨h.1,h.2.1, fun a ha hb => h.2.2 a ha a hb rfl⟩

theorem row_sub {r : Row} {p : Rows} (h : r ∈ p) : r ⊆ p.flatten :=
  fun _ ha => mem_flatten.mpr ⟨r,h,ha⟩

theorem nodup_of_row {r : Row} {p : Rows} (h : r ∈ p) (d : p.flatten.Nodup) :
    r.Nodup := by
  obtain ⟨l,t,rfl⟩ := mem_iff_append.mp h
  exact (nodup_cons_parts (perm_middle.flatten.nodup_iff.mp d)).1

theorem allperm {α} {l r : List α} {p : α → Prop} (h : l.Perm r) :
    (∀ i ∈ l, p i) ↔ ∀ i ∈ r, p i :=
  ⟨fun f i hi => f i (h.mem_iff.mpr hi), fun f i hi => f i (h.mem_iff.mp hi)⟩

theorem map_extends {α β} [Inhabited β] [DecidableEq α] (s : List α) (t : List β)
    (nd : s.Nodup) (len : s.length = t.length) : ∃ f : α → β, s.map f = t := by
  induction s generalizing t with
  | nil => exact ⟨fun _ => default, by cases t <;> simp_all⟩
  | cons a s ih =>
    cases t with
    | nil => simp at len
    | cons b t =>
      rw [nodup_cons] at nd
      obtain ⟨f, hf⟩ := ih t nd.2 (by simpa using len)
      refine ⟨fun x => if x = a then b else f x, ?_⟩
      rw [map_cons, ite_eq_left rfl, ← hf]
      exact congrArg (List.cons b) (map_inj_left.mpr (fun x hx =>
        ite_eq_right (fun (e : x = a) => nd.1 (e ▸ hx))))

end Class12
