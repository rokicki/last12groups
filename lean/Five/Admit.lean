import Five.Paths

/-! A bound at one point propagates along every affordable path.
We need only a one-sided inequality for the saved minimum. -/
namespace Crown.Frame.Sight
open List Col
variable {α : Type} {u v : Nat} {c : Col} {s t : Tone}

open Class12 (roll)


namespace Route
variable {i j k m n d : Nat} {a b : Leg} {p q l r g : List Leg} {x y z : Int}

variable {G : Index} {ok : Guard} {M N : Level} {s₀ : Point} {t₀ : Stair}

theorem possible_of (h : Covers M s₀ x) (u : x<y) : possible M s₀ y := by
  obtain ⟨w,e,v⟩ := h
  rw [possible,e];simp;omega

theorem relax_old {z : Int} {f : Point → Int → Bool} (p : Covers M s₀ z) :
    Covers (relax f x y M a) s₀ z := by
  rw [relax];split
  · exact p.stay _ _
  · exact p

theorem extend_new {f : Point → Int → Bool} (h : Covers M (a.src,y) x)
    (m : a ∈ g) (b : 0 ≤ y + a.jump)
    (u : ∀ z ≤ x + a.loss, f (a.dst,y+a.jump) z) :
    Covers (extend (table g) f M) (a.dst,y+a.jump) (x+a.loss) := by
  obtain ⟨d,w,v⟩ := h.listing
  refine fold_cover (fun _ _ p => fold_cover (fun _ _ t => relax_old t) (.inl p))
    (.inr ⟨_,w,fun n => ?_⟩)
  refine fold_cover (fun _ _ t => relax_old t)
    (.inr ⟨_,index_mem Leg.src m,fun _ => ?_⟩)
  have e := Int.add_le_add_right v a.loss
  rw [relax,ite_eq_left (And.intro b (u _ e))]
  exact (improve_self _ _ _).mono e

structure Admission (g : List Leg) (ok : Guard) (M : Level) (i : Nat)
    (l : List Leg) (j : Nat) : Prop where
  path : way i l j
  sub : l ⊆ g
  high : above l
  base : Covers M (i,0) 0
  guard : ∀ p q k, l=p++q → way i p k → way k q j →
    ∀ z ≤ loss p, ok p.length (k,rise p) z

theorem Admission.left (h : Admission g ok M i (p++q) j)
    (w : way i p k) (e : way k q j) : Admission g ok M i p k where
  path := w
  sub := (append_subset.mp h.sub).1
  high := h.high.left
  base := h.base
  guard := by
    rintro a b u rfl s t
    exact h.guard a (b++q) u (append_assoc _ _ _) s (way_append.mpr ⟨k,t,e⟩)

theorem Admission.saved (h : Admission g ok M i l j) :
    Covers (last (build (table g) ok M l.length)) (j,rise l) (loss l) := by
  induction l using from_right generalizing j with
  | z =>
    have e : i=j := h.path
    subst j;exact h.base
  | s p a ih =>
    obtain ⟨k,f,w⟩ := way_append.mp h.path
    have r := ih (h.left f w)
    obtain ⟨rfl,rfl⟩ := (show a.src=k ∧ a.dst=j from w)
    have u := h.guard _ [] _ (append_nil _).symm h.path rfl
    have b := h.high.top
    simp only [length_append,length_cons,length_nil,rise_append,rise_cons,rise_nil,
      loss_append,loss_cons,loss_nil,Int.add_zero] at u b ⊢
    rw [build]
    exact extend_new r (h.sub (by simp)) b u

@[simp] theorem size_build (G : Index) (ok : Guard) (M : Level) (n : Nat) :
    (build G ok M n).length=n+1 := by
  induction n <;> simp_all [build]

theorem get_build (G : Index) (ok : Guard) (M : Level) (u : k≤n) :
    (build G ok M n).reverse.getD k ∅ = last (build G ok M k) := by
  induction n with
  | zero => rw [show k=0 by omega];rfl
  | succ n ih =>
    rw [build,reverse_cons]
    by_cases e : k=n+1
    · rw [e,getD_eq_getElem?_getD,getElem?_append_right (by simp),length_reverse,
        size_build,Nat.sub_self]
      rfl
    rw [getD_eq_getElem?_getD,getElem?_append_left (by simp;omega)]
    exact ih (by omega)

end Route
end Crown.Frame.Sight
