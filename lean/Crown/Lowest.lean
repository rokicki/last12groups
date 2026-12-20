import Crown.Road
/-! Start at a minimum partial height and split within one face
of the halfway point. -/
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

def above (l : List Road) := ∀ p q, l=p++q -> 0 ≤ rise p

theorem lowest (l : List Road) :
    ∃ p q, l=p++q ∧ ∀ r s, l=r++s -> rise p ≤ rise r := by
  induction l with
  | nil =>
    refine ⟨[],[],rfl,?_⟩
    intro r s h
    have : r=[] := (append_eq_nil_iff.mp h.symm).1
    rw [this];omega
  | cons a l ih =>
    obtain ⟨p,q,j,w⟩ := ih
    by_cases x : rise (a::p) ≤ 0
    · refine ⟨a::p,q,by rw [cons_append,<-j],?_⟩
      intro r s h
      rcases cons_eq_append_iff.mp h with ⟨rfl,_⟩|⟨u,rfl,t⟩
      · exact x
      simpa only [rise_cons] using Int.add_le_add_left (w _ _ t) a.step
    · refine ⟨[],a::l,rfl,?_⟩
      intro r s h
      rcases cons_eq_append_iff.mp h with ⟨rfl,_⟩|⟨u,rfl,t⟩
      · exact Int.le_refl _
      have := w _ _ t
      simp only [rise_nil,rise_cons] at *
      omega

theorem start_low (z : rise l=0) (h : way i l i) (m : l ⊆ g) :
    ∃ j t, way j t j ∧ t ⊆ g ∧ rise t=0 ∧ span t=span l ∧ loss t=loss l ∧ above t := by
  obtain ⟨p,q,rfl,e⟩ := lowest l
  obtain ⟨j,u,v⟩ := way_append.mp h
  rw [rise_append] at z
  have w := append_subset.mp m
  refine ⟨j,q++p,way_append.mpr ⟨i,v,u⟩,append_subset.mpr w.symm,
    by rw [rise_append];omega,by simp [Nat.add_comm],by simp [Int.add_comm],?_⟩
  intro r s t
  rcases append_eq_append_iff.mp t with ⟨a,y,x⟩|⟨a,y,x⟩
  · have k := e a (s++q) (by rw [x,append_assoc])
    rw [y,rise_append]
    omega
  · have k := e (p++r) a (by rw [y,append_assoc])
    rw [rise_append] at k;omega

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

theorem cut (h : sound l) (u : n≤span l) :
    ∃ p q, l=p++q ∧ n≤span p ∧ span p≤n+2 := by
  induction l generalizing n with
  | nil => exact ⟨[],[],rfl,u,by simp⟩
  | cons a l ih =>
    by_cases z : n=0
    · exact ⟨[],a::l,rfl,by simp [z],by simp⟩
    have e := (h a mem_cons_self).2.2
    rw [span_cons] at u
    by_cases b : n≤a.len
    · exact ⟨[a],l,rfl,by simpa using b,by simp;omega⟩
    obtain ⟨p,q,rfl,j,k⟩ := ih (h.sub (by simp)) (show n-a.len≤span l by omega)
    exact ⟨a::p,q,rfl,by rw [span_cons];omega,by rw [span_cons];omega⟩

theorem halfway (h : sound l) (s : span l=2*m) :
    ∃ p q, l=p++q ∧ m≤span p+1 ∧ span p≤m+1 := by
  obtain ⟨p,q,y,j,k⟩ := cut h (show m-1≤span l by omega)
  by_cases v : m=0
  · exact ⟨[],l,rfl,by simp [v],by simp⟩
  exact ⟨p,q,y,by omega,by omega⟩
end Ways
end One
end Crown.Frame
