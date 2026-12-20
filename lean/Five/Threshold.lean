import Five.Limits

/-! A walk of negative slack is detected at a lowest partial
height. Recover the whole walk, keeping its original labels. -/
namespace Crown.Frame.Sight
open List Col
variable {α : Type} {u v : Nat} {c : Col} {s t : Tone}

open Class12 (roll)


namespace Route
variable {i j k m n d : Nat} {a b : Leg} {p q l r g : List Leg} {x y z : Int}

variable {G : Index} {ok : Guard} {M N : Level} {s₀ : Point} {t₀ : Stair}

theorem Circuit.traced (h : Circuit g i l) (w : paid g)
    (e : l.length%2=0) :
    l ∈ trips (table g) (table (back g)) (floors g (table g))
      (floors (back g) (table (back g))) l.length i := by
  have y := h.reverse.initial w.reverse
  rw [back_len,back_back] at y
  rw [trips,h.initial w,y,Bool.and_self,ite_eq_left rfl]
  obtain ⟨p,q,rfl,d,f⟩ : ∃ p q, l=p++q ∧ p.length=l.length/2 ∧ q.length=l.length/2 :=
    ⟨l.take (l.length/2),l.drop (l.length/2),(take_append_drop _ _).symm,
      by simp [Nat.min_eq_left (show l.length/2 ≤ l.length by omega)],by rw [length_drop];omega⟩
  obtain ⟨k,a,b⟩ := way_append.mp h.moves
  have u := h.half w a b
  have t := h.reverse
  rw [back_append] at t
  have v := t.half w.reverse b.reverse a.reverse
  rw [back_back,← back_append,back_len] at v
  have g0 := u.nonempty
  rw [d] at g0
  have z := recovered_pair u v h.cheap h.balance
  rw [back_len,d,f] at z
  simp only [Route.half,g0,Bool.false_eq_true,↓reduceIte]
  exact z

theorem Circuit.found (h : Circuit g i l) (w : paid g)
    (e : l.length%2=0) : l ∈ Route.cheap g := by
  have c := h.low
  have d := h.upper
  have u : l.length ∈ degrees := by simp only [degrees,mem_cons,not_mem_nil,or_false];omega
  exact over_cases u (over_cases h.start (h.traced w e))

theorem lowest (l : List Leg) :
    ∃ p q, l=p++q ∧ ∀ r s, l=r++s → rise p ≤ rise r := by
  induction l with
  | nil =>
    refine ⟨[],[],rfl,?_⟩
    intro r s h
    rw [(append_eq_nil_iff.mp h.symm).1]
    exact Int.le_refl _
  | cons a l ih =>
    obtain ⟨p,q,j,w⟩ := ih
    by_cases x : rise (a::p) ≤ 0
    · refine ⟨a::p,q,by rw [cons_append,← j],?_⟩
      intro r s h
      rcases cons_eq_append_iff.mp h with ⟨rfl,_⟩|⟨u,rfl,t⟩
      · exact x
      simpa only [rise_cons] using Int.add_le_add_left (w _ _ t) a.jump
    · refine ⟨[],a::l,rfl,?_⟩
      intro r s h
      rcases cons_eq_append_iff.mp h with ⟨rfl,_⟩|⟨u,rfl,t⟩
      · exact Int.le_refl _
      have := w _ _ t
      simp only [rise_nil,rise_cons] at *
      omega

theorem detect (w : paid g) (h : way i l i) (m : l ⊆ g) (z : rise l=0)
    (lo : 12≤l.length) (up : l.length≤24) (even : l.length%2=0)
    (v : loss l<cap l.length) : ∃ p q, l=p++q ∧ q++p ∈ cheap g := by
  obtain ⟨p,q,rfl,e⟩ := lowest l
  obtain ⟨j,u,b⟩ := way_append.mp h
  rw [rise_append] at z
  have a : (q++p).length = (p++q).length := by simp [Nat.add_comm]
  refine ⟨p,q,rfl,Circuit.found (i:=j) ?_ w (by rw [a];exact even)⟩
  refine ⟨way_append.mpr ⟨_,b,u⟩,append_subset.mpr (append_subset.mp m).symm,?_,
    by rw [rise_append];omega,by rw [a];exact lo,by rw [a];exact up,?_⟩
  · intro r s t
    rcases append_eq_append_iff.mp t with ⟨k,y,x⟩|⟨k,y,x⟩
    · have := e k (s++q) (by rw [x,append_assoc])
      rw [y,rise_append];omega
    · have := e (p++r) k (by rw [y,append_assoc])
      rw [rise_append] at this;omega
  · rw [a,loss_append,Int.add_comm,← loss_append];exact v

end Route
end Crown.Frame.Sight
