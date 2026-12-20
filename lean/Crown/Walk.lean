import Crown.Home

/-! A closed rotation has a canonical reading starting at any ray. -/
namespace Crown.Frame
open List
open Class12 (roll)

section
variable {α : Type}
def advance (f : α -> α) (a : α) : Nat -> α
  | 0 => a
  | n+1 => f (advance f a n)

def walk (f : α -> α) (a : α) : Nat -> List α
  | 0 => []
  | n+1 => a :: walk f (f a) n

variable {f : α -> α} {a b : α} {p q : List α} {i j k : Nat}

@[simp] theorem advance_self (f : α -> α) (a : α) (n : Nat) :
    advance f (f a) n = f (advance f a n) := by
  induction n <;> simp_all [advance]

theorem advance_add (f : α -> α) (a : α) (i j : Nat) :
    advance f a (i+j) = advance f (advance f a i) j := by
  induction j <;> simp_all [advance]

@[simp] theorem walk_length (f : α -> α) (a : α) (n : Nat) :
    (walk f a n).length = n := by induction n generalizing a <;> simp_all [walk]

theorem walk_add (f : α -> α) (a : α) (i j : Nat) :
    walk f a (i+j) = walk f a i ++ walk f (advance f a i) j := by
  induction i generalizing a with
  | zero => simp [walk,advance]
  | succ i ih => simp only [Nat.succ_add,walk,cons_append,ih,advance,advance_self]

theorem walk_in : b ∈ walk f a j ↔ ∃ i < j, advance f a i = b := by
  induction j generalizing a with
  | zero => simp [walk]
  | succ j ih =>
    rw [walk,mem_cons,ih]
    constructor
    · rintro (rfl|⟨i,h,rfl⟩)
      · exact ⟨0,Nat.zero_lt_succ _,rfl⟩
      · exact ⟨i+1,Nat.succ_lt_succ h,(advance_self _ _ _).symm⟩
    · rintro ⟨_|i,h,rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨i,Nat.lt_of_succ_lt_succ h,advance_self _ _ _⟩

theorem walk_get (hi : i < j) :
    (walk f a j)[i]'(by simp [hi]) = advance f a i := by
  induction j generalizing i a with
  | zero => omega
  | succ j ih =>
    cases i with
    | zero => rfl
    | succ i =>
      change (walk f (f a) j)[i]'(by simp; omega) = _
      rw [ih (by omega),advance_self,advance]

theorem walk_unique (nd : (walk f a k).Nodup) (hi : i < k) (hj : j < k)
    (e : advance f a i = advance f a j) : i=j := by
  rw [<-walk_get hi,<-walk_get hj] at e
  exact (List.Nodup.getElem_inj nd).mp e

theorem follow (h : (a::p).map f = p ++ [b]) :
    walk f a (p.length+1) = a::p ∧ advance f a (p.length+1) = b := by
  induction p generalizing a with
  | nil => simpa [walk,advance] using h
  | cons x p ih =>
    simp only [map_cons,cons_append,cons.injEq] at h
    obtain ⟨s,t⟩ := ih h.2
    rw [length_cons,walk,h.1,s,advance,<-advance_self f a,h.1,t]
    exact ⟨rfl,rfl⟩

theorem reading (h : p.map f = roll p) (m : a ∈ p) :
    (walk f a p.length).Perm p ∧ advance f a p.length = a := by
  obtain ⟨t,pm,g⟩ := turn_to m h
  have l := pm.length_eq
  rw [l,length_cons,(follow g).1]
  exact ⟨pm.symm,(follow g).2⟩

theorem walk_closed (h : advance f a k = a) :
    (walk f a k).map f = roll (walk f a k) := by
  have nxt (a : α) (j : Nat) : (walk f a j).map f = walk f (f a) j := by
    induction j generalizing a <;> simp_all [walk]
  cases k with
  | zero => rfl
  | succ k =>
    rw [nxt,walk_add f (f a) k 1,walk.eq_2 f a,roll]
    rw [advance_self,<-show advance f a (k+1) = f (advance f a k) from rfl,h]
    rfl
end
end Crown.Frame
