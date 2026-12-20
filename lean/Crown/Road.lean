import Crown.HighSteps
/-! Weighted paths, with lengths in faces. -/
namespace Crown.Frame
open List Col
open Class12 (D Row Rows Paint par par_perm Integral Exact roll roll_perm
  Motion Rotates Rotations on_set injective_on map_extends nodup_cons_parts
  row_sub allperm par_point par_map par_xor par_agree)
variable {d : Job} {F : Frame d} {u : F.Names} {P Q : Rows} {r s : Row} {n : Int}

namespace One
open Net (hit)

namespace Ways
variable {i j k m n : Nat} {a b : Road} {p q l r g : List Road}

def span (l : List Road) := (l.map Road.len).sum
def rise (l : List Road) := (l.map Road.step).sum
def loss (l : List Road) := (l.map Road.loss).sum
def way (i : Nat) : List Road -> Nat -> Prop
  | [],j => i=j
  | a::p,j => a.src=i ∧ way a.dst p j

def rev (a : Road) : Road := ⟨a.dst,a.src,a.len,-a.step,a.loss⟩
def back (l : List Road) := l.reverse.map rev
def sound (l : List Road) := ∀ a ∈ l, 0≤a.loss ∧ 1≤a.len ∧ a.len≤3

@[simp] theorem span_nil : span []=0 := rfl
@[simp] theorem rise_nil : rise []=0 := rfl
@[simp] theorem loss_nil : loss []=0 := rfl
@[simp] theorem span_cons (a : Road) (p : List Road) : span (a::p)=a.len+span p := by simp [span]
@[simp] theorem rise_cons (a : Road) (p : List Road) : rise (a::p)=a.step+rise p := by simp [rise]
@[simp] theorem loss_cons (a : Road) (p : List Road) : loss (a::p)=a.loss+loss p := by simp [loss]
@[simp] theorem span_append (p q : List Road) : span (p++q)=span p+span q := by simp [span]
@[simp] theorem rise_append (p q : List Road) : rise (p++q)=rise p+rise q := by simp [rise]
@[simp] theorem loss_append (p q : List Road) : loss (p++q)=loss p+loss q := by simp [loss]
@[simp] theorem back_nil : back []=[] := rfl
@[simp] theorem back_cons (a : Road) (p : List Road) : back (a::p)=back p++[rev a] := by simp [back]
@[simp] theorem back_append (p q : List Road) : back (p++q)=back q++back p := by simp [back]
@[simp] theorem back_back (p : List Road) : back (back p)=p := by
  induction p with
  | nil => rfl
  | cons a l ih => simp [ih,rev]

@[simp] theorem span_back (p : List Road) : span (back p)=span p := by
  induction p with
  | nil => rfl
  | cons a p ih => simp [ih,rev,Nat.add_comm]
@[simp] theorem rise_back (p : List Road) : rise (back p)= -rise p := by
  induction p with
  | nil => rfl
  | cons a p ih => simp [ih,rev];omega
@[simp] theorem loss_back (p : List Road) : loss (back p)=loss p := by
  induction p with
  | nil => rfl
  | cons a p ih => simp [ih,rev,Int.add_comm]

theorem way_append : way i (p++q) j ↔ ∃ k, way i p k ∧ way k q j := by
  induction p generalizing i with
  | nil => simp [way]
  | cons a p ih =>
    simp only [cons_append,way,ih]
    grind

theorem way.backwards (h : way i p j) : way j (back p) i := by
  induction p generalizing i with
  | nil => exact Eq.symm h
  | cons a p ih =>
    rw [way] at h
    rw [back_cons,way_append]
    exact ⟨_,ih h.2,rfl,h.1⟩

theorem sound.sub (h : sound g) (u : l ⊆ g) : sound l := fun a m => h a (u m)

theorem sound.backwards (h : sound g) : sound (back g) := by
  intro a e
  obtain ⟨b,m,rfl⟩ := mem_map.mp e
  exact h b (mem_reverse.mp m)

theorem sound.positive (h : sound l) : 0 ≤ loss l := by
  induction l with
  | nil => exact Int.le_refl _
  | cons a l ih =>
    rw [loss_cons]
    exact Int.add_nonneg (h a mem_cons_self).1 (ih (h.sub (subset_cons_of_subset a (Subset.refl _))))

theorem sound.ne (h : sound l) (y : l≠[]) : 0<span l := by
  cases l with
  | nil => contradiction
  | cons a l => have := (h a mem_cons_self).2.1;rw [span_cons];omega

theorem backward_sub (h : l ⊆ g) : back l ⊆ back g := by
  intro a m
  obtain ⟨b,e,rfl⟩ := mem_map.mp m
  exact mem_map_of_mem (mem_reverse.mpr (h (mem_reverse.mp e)))

theorem from_right (P : List Road -> Prop) (z : P [])
    (s : ∀ p a, P p -> P (p++[a])) (l : List Road) : P l := by
  suffices ∀ t : List Road, P t.reverse by simpa using this l.reverse
  intro t
  induction t with
  | nil => exact z
  | cons a t ih => rw [reverse_cons];exact s t.reverse a ih

end Ways
end One
end Crown.Frame
