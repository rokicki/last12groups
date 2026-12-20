import Crown.Heights
/-! Every partial walk under the threshold is retained or improved. -/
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

variable {G : Index} {t : Levels} {x y : Int}

@[simp] theorem tab_length (G : Index) (i n : Nat) : (tab G i n).length=n+1 := by
  induction n <;> simp_all [tab]

theorem get_tab (G : Index) (i : Nat) (h : k≤n) :
    get (tab G i n) k=get (tab G i k) k := by
  induction n with
  | zero => rw [show k=0 by omega]
  | succ n ih =>
    by_cases t : k=n+1
    · rw [t]
    rw [tab,get,getD_eq_getElem?_getD,getElem?_append_left (by simp;omega)]
    exact ih (by omega)

theorem tab_last (G : Index) (i n : Nat) :
    get (tab G i (n+1)) (n+1)=finish G (n+1) (tab G i n) := by
  rw [tab,get,getD_eq_getElem?_getD,getElem?_append_right (by simp),tab_length,Nat.sub_self]
  rfl

theorem finish_new (w : Covers (get t (n-a.len)) (a.src,y) x) (e : a ∈ g)
    (r : 1≤a.len ∧ a.len≤3) (s : a.len≤n) (h : 0≤y+a.step) (c : x+a.loss<cap n) :
    Covers (finish (edges g) n t) (a.dst,y+a.step) (x+a.loss) := by
  have p := extend_new w e h c
  rcases (show a.len=1 ∨ a.len=2 ∨ a.len=3 by omega) with v|v|v
  · rw [v] at p
    rw [finish];split
    · apply extend_old;split
      · exact extend_old (p _) _ _ _ _
      · exact p _
    · split
      · exact extend_old (p _) _ _ _ _
      · exact p _
  · rw [v] at p
    rw [finish,ite_eq_left (show 2≤n by omega)]
    split
    · exact extend_old (p _) _ _ _ _
    · exact p _
  · rw [v] at p
    rw [finish,ite_eq_left (show 3≤n by omega)]
    exact p _

def record (g : List Road) (i j : Nat) (l : List Road) :=
  Covers (get (tab (edges g) i (span l)) (span l)) (j,rise l) (loss l)

theorem record_more (w : record g i a.src l) (e : a ∈ g)
    (r : 1≤a.len ∧ a.len≤3) (h : 0≤rise l+a.step)
    (c : loss l+a.loss<cap (span l+a.len)) : record g i a.dst (l++[a]) := by
  rw [record] at *
  simp only [span_append,rise_append,loss_append,span_cons,rise_cons,loss_cons,span_nil,
    rise_nil,loss_nil,Nat.add_zero,Int.add_zero]
  generalize k : span l+a.len=n at *
  cases n with
  | zero => omega
  | succ n =>
    rw [tab_last]
    apply finish_new _ e r (by omega) h c
    rw [show n+1-a.len=span l by omega,get_tab _ _ (show span l≤n by omega)]
    exact w

theorem cap_order (h : k≤n) : cap n≤cap k := by
  unfold cap rateUnit
  omega

theorem record_path (gg : sound g) (c : l ⊆ g) (w : way i l j) (h : above l)
    (v : loss l<cap (span l)) : record g i j l := by
  revert j c
  induction l using from_right with
  | z =>
    intro j _ u
    rw [way] at u
    subst j
    exact improve_self ∅ (i,0) 0
  | s p a ih =>
    intro j c w
    obtain ⟨k,r,b⟩ := way_append.mp w
    simp only [way] at b
    obtain ⟨rfl,rfl⟩ := b
    have e := c (a:=a) (by simp)
    have d := gg _ e
    have z := h _ [] (append_nil _).symm
    simp only [rise_append,rise_cons,rise_nil,Int.add_zero] at z
    simp only [span_append,span_cons,span_nil,loss_append,loss_cons,loss_nil,
      Nat.add_zero,Int.add_zero] at v
    have p₀ := cap_order (Nat.le_add_right (span p) a.len)
    exact record_more (ih h.left (by omega) (append_subset.mp c).1 r) e d.2 z v
end Ways
end One
end Crown.Frame
