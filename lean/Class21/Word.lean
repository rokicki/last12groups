import Std
/-!
Insertions of a word from a prescribed family carry an integer charge.
The diamond property retains the two charges, even when two insertions
are made in the same gap.
-/
namespace Class21

open List
abbrev Rules (A : Type) := List A → Int → Prop
variable {A : Type} {R : Rules A} {u v w : List A} {m n : Int}

def Inserted (R : Rules A) (u v : List A) (n : Int) : Prop :=
  ∃ s t z, u = s ++ t ∧ v = s ++ z ++ t ∧ R z n

inductive Grow (R : Rules A) (u : List A) : List A → Int → Prop
  | refl : Grow R u u 0
  | more {v w j k} : Grow R u v j → Inserted R v w k → Grow R u w (j+k)

theorem Inserted.diamond (a : Inserted R u v m) (b : Inserted R u w n) :
    ∃ z, Inserted R v z n ∧ Inserted R w z m := by
  obtain ⟨s,t,i,rfl,rfl,hi⟩ := a
  obtain ⟨r,f,j,e,rfl,hj⟩ := b
  rcases append_eq_append_iff.mp e with ⟨k,rfl,rfl⟩ | ⟨k,rfl,rfl⟩
  · exact ⟨s ++ i ++ k ++ j ++ f,
      ⟨s ++ i ++ k,f,j,by simp,rfl,hj⟩, ⟨s,k ++ j ++ f,i,by simp,by simp,hi⟩⟩
  · exact ⟨r ++ j ++ k ++ i ++ t,
      ⟨r,k ++ i ++ t,j,by simp,by simp,hj⟩, ⟨r ++ j ++ k,t,i,by simp,rfl,hi⟩⟩

theorem Grow.single (a : Inserted R u v m) : Grow R u v m := by
  simpa using (Grow.refl.more a)

theorem Grow.trans (a : Grow R u v m) (b : Grow R v w n) : Grow R u w (m+n) := by
  induction b with
  | refl => simpa
  | more _ h ih => rw [← Int.add_assoc]; exact ih.more h

theorem Grow.strip (a : Grow R u v m) (b : Inserted R u w n) :
    ∃ z, Inserted R v z n ∧ Grow R w z m := by
  induction a with
  | refl => exact ⟨w,b,.refl⟩
  | more _ h ih =>
    obtain ⟨z,hz,f⟩ := ih
    obtain ⟨_,g,k⟩ := h.diamond hz
    exact ⟨_,g,f.more k⟩

theorem Grow.diamond (a : Grow R u v m) (b : Grow R u w n) :
    ∃ z, Grow R v z n ∧ Grow R w z m := by
  induction a with
  | refl => exact ⟨w,b,.refl⟩
  | more _ h ih =>
    obtain ⟨_,h',g⟩ := ih
    obtain ⟨_,r,s⟩ := h'.strip h
    exact ⟨_,s,g.more r⟩

theorem Grow.context (a : Grow R u v m) (l r : List A) :
    Grow R (l ++ u ++ r) (l ++ v ++ r) m := by
  induction a with
  | refl => exact .refl
  | more _ h ih =>
    obtain ⟨s,t,z,rfl,rfl,hz⟩ := h
    exact ih.more ⟨l++s,t++r,z,by simp,by simp,hz⟩

def Join (R : Rules A) (u v : List A) (n : Int) : Prop :=
  ∃ w i j, Grow R u w i ∧ Grow R v w j ∧ i-j=n

theorem Join.refl (u : List A) : Join R u u 0 :=
  ⟨u,0,0,.refl,.refl,rfl⟩

theorem Join.symm (a : Join R u v m) : Join R v u (-m) := by
  obtain ⟨w,i,j,f,g,rfl⟩ := a
  exact ⟨w,j,i,g,f,by omega⟩

theorem Join.trans (a : Join R u v m) (b : Join R v w n) :
    Join R u w (m+n) := by
  obtain ⟨_,_,_,f,g,rfl⟩ := a
  obtain ⟨_,_,_,i,j,rfl⟩ := b
  obtain ⟨_,r,s⟩ := g.diamond i
  exact ⟨_,_,_,f.trans r,j.trans s,by omega⟩

theorem Join.context (a : Join R u v m) (l r : List A) :
    Join R (l ++ u ++ r) (l ++ v ++ r) m := by
  obtain ⟨_,_,_,h,g,rfl⟩ := a
  exact ⟨_,_,_,h.context l r,g.context l r,rfl⟩

theorem Join.append (a : Join R u v m) (l : List A) :
    Join R (u ++ l) (v ++ l) m := by simpa using a.context [] l

theorem Join.rule (h : R u m) : Join R [] u m :=
  ⟨u,m,0,Grow.single ⟨[],[],u,rfl,by simp,h⟩,.refl,by omega⟩

end Class21
