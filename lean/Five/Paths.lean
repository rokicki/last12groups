import Five.Depth

/-! A path can be cut and reversed. An initial segment of a
balanced path started at minimum height stays above zero. -/
namespace Crown.Frame.Sight
open List Col
variable {α : Type} {u v : Nat} {c : Col} {s t : Tone}

open Class12 (roll)


namespace Route
variable {i j k m n d : Nat} {a b : Leg} {p q l r g : List Leg} {x y z : Int}

def way (i : Nat) : List Leg → Nat → Prop
  | [],j => i=j
  | a::p,j => a.src=i ∧ way a.dst p j

def above (l : List Leg) := ∀ p q, l=p++q → 0 ≤ rise p
def paid (l : List Leg) := ∀ a ∈ l, 0 ≤ a.loss ∧ -2 ≤ a.jump ∧ a.jump ≤ 2

@[simp] theorem rise_nil : rise []=0 := rfl
@[simp] theorem loss_nil : loss []=0 := rfl
@[simp] theorem rise_cons (a : Leg) (p : List Leg) : rise (a::p)=a.jump+rise p := by simp [rise]
@[simp] theorem loss_cons (a : Leg) (p : List Leg) : loss (a::p)=a.loss+loss p := by simp [loss]
@[simp] theorem rise_append (p q : List Leg) : rise (p++q)=rise p+rise q := by simp [rise]
@[simp] theorem loss_append (p q : List Leg) : loss (p++q)=loss p+loss q := by simp [loss]
@[simp] theorem back_nil : back []=[] := rfl
@[simp] theorem back_len (l : List Leg) : (back l).length=l.length := by simp [back]
@[simp] theorem back_cons (a : Leg) (p : List Leg) : back (a::p)=back p++[rev a] := by simp [back]
@[simp] theorem back_append (p q : List Leg) : back (p++q)=back q++back p := by simp [back]
@[simp] theorem rev_rev (a : Leg) : rev (rev a) = a := by simp [rev]
@[simp] theorem back_back (p : List Leg) : back (back p)=p := by
  induction p <;> simp_all
@[simp] theorem rise_back (p : List Leg) : rise (back p)= -rise p := by
  induction p <;> simp_all [rev] <;> omega
@[simp] theorem loss_back (p : List Leg) : loss (back p)=loss p := by
  induction p <;> simp_all [rev,Int.add_comm]

theorem way_append : way i (p++q) j ↔ ∃ k, way i p k ∧ way k q j := by
  induction p generalizing i with
  | nil => simp [way]
  | cons a p ih =>
    simp only [cons_append,way,ih]
    grind

theorem way.reverse (h : way i p j) : way j (back p) i := by
  induction p generalizing i with
  | nil => exact Eq.symm h
  | cons a p ih =>
    rw [way] at h
    rw [back_cons,way_append]
    exact ⟨_,ih h.2,rfl,h.1⟩

theorem way.start (h : way i p j) (u : p ⊆ g) (n : 0<p.length) : i ∈ sources g := by
  cases p with
  | nil => contradiction
  | cons a p => exact mem_distinct.mpr (mem_map.mpr ⟨a,u mem_cons_self,h.1⟩)

theorem backward_sub (h : l ⊆ g) : back l ⊆ back g := by
  intro a m
  obtain ⟨b,e,rfl⟩ := mem_map.mp m
  exact mem_map_of_mem (mem_reverse.mpr (h (mem_reverse.mp e)))

theorem paid.sub (h : paid g) (u : l ⊆ g) : paid l := fun a m => h a (u m)
theorem paid.reverse (h : paid g) : paid (back g) := by
  intro a e
  obtain ⟨b,m,rfl⟩ := mem_map.mp e
  have := h b (mem_reverse.mp m)
  simp only [rev];omega

theorem paid.bounds (h : paid l) :
    0 ≤ loss l ∧ -2*(l.length:Int) ≤ rise l ∧ rise l ≤ 2*(l.length:Int) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have := h a mem_cons_self
    have := ih (h.sub (by simp))
    rw [loss_cons,rise_cons,length_cons]
    omega

theorem above.left (h : above (p++q)) : above p := by
  rintro r s rfl
  exact h r (s++q) (append_assoc _ _ _)

theorem above.right (h : above (p++q)) (z : rise (p++q)=0) : above (back q) := by
  intro r s w
  have k := congrArg back w
  simp only [back_back,back_append] at k
  have y := h (p++back s) (back r) (by rw [k,append_assoc])
  rw [k] at z
  simp only [rise_append,rise_back] at y z
  omega

theorem above.reverse (h : above l) (z : rise l=0) : above (back l) :=
  above.right (p:=[]) h z

theorem above.top (h : above l) : 0 ≤ rise l := h _ [] (append_nil _).symm

theorem from_right (P : List Leg → Prop) (z : P [])
    (s : ∀ p a, P p → P (p++[a])) (l : List Leg) : P l := by
  suffices ∀ t : List Leg, P t.reverse by simpa using this l.reverse
  intro t
  induction t with
  | nil => exact z
  | cons a t ih => rw [reverse_cons];exact s t.reverse a ih

end Route
end Crown.Frame.Sight
