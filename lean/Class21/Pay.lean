import Class21.Tags
/-!
Local obligations for an integer certificate. Allocations include an
extra three on every side to allow all calculations to use naturals.
-/
namespace Class21
open List

structure Prices where
  V : Tag → Tag → Tag → Tag → Nat
  A : Tag → Tag → Tag → Tag → Nat

namespace Prices
variable (w : Prices)

def edge (l i a b c d : Tag) : Prop :=
  w.V a l i b + w.V c (P i) (N l) d + 6 ≤
    w.A c l i b + w.A a (P i) (N l) d

def square (i a b c d : Tag) : Prop :=
  w.A d a i (N b) + w.A a b (N i) (N c) +
  w.A b c (N (N i)) (N d) + w.A c d (N (N (N i))) (N a) ≤ 28

def pentagon (i a b c d e : Tag) : Prop :=
  w.A e a i (N b) + w.A a b (N i) (N c) +
  w.A b c (N (N i)) (N d) + w.A c d (N (N (N i))) (N e) +
  w.A d e (N (N (N (N i)))) (N a) ≤ 39

end Prices

def base4 (i : Tag) : Prop := i=5 ∨ i=9 ∨ i=18 ∨ i=22
def base5 (i : Tag) : Prop := i=0 ∨ i=13

structure EdgeProof (w : Prices) : Prop where
  arc : ∀ l i a b c d, linked l i → linked a l → linked i b →
    linked c (P i) → linked (N l) d → w.edge l i a b c d

structure FaceProof (w : Prices) : Prop where
  four : ∀ i a b c d, base4 i → linked a i → linked b (N i) → linked c (N (N i)) →
    linked d (N (N (N i))) → w.square i a b c d
  five : ∀ i a b c d e, base5 i → linked a i → linked b (N i) → linked c (N (N i)) →
    linked d (N (N (N i))) → linked e (N (N (N (N i)))) → w.pentagon i a b c d e

namespace Surface
variable {T : Type} (r : Surface T) (w : Prices)

noncomputable def nbr (x : T) := r.tag (r.R x)
noncomputable def cost (x : T) : Nat :=
  if r.small x then 8 else w.V (r.nbr (r.R x)) (r.nbr x) (r.tag x) (r.tag (r.U x))
noncomputable def rent (x : T) : Nat :=
  if r.small x then 11 else w.A (r.nbr (r.prev x)) (r.nbr x) (r.tag x) (r.tag (r.U x))

theorem meets {x : T} (h : r.Live x) : linked (r.nbr x) (r.tag x) := by
  simpa [nbr] using r.compat (r.liveR h)

theorem cost_live {x : T} (h : r.Live x) :
    r.cost w x = w.V (r.nbr (r.R x)) (r.nbr x) (r.tag x) (r.tag (r.U x)) :=
  ite_eq_right (by simp [show r.small x = false from h])

theorem rent_live {x : T} (h : r.Live x) :
    r.rent w x = w.A (r.nbr (r.prev x)) (r.nbr x) (r.tag x) (r.tag (r.U x)) :=
  ite_eq_right (by simp [show r.small x = false from h])

theorem price (h : EdgeProof w) (x : T) :
    r.cost w x + r.cost w (r.mate x) + 6 ≤ r.rent w x + r.rent w (r.mate x) := by
  cases e : r.small x with
  | true => simp [cost,rent,mate,e]
  | false =>
    have g : r.Live x := e
    let y := r.U (r.prev x)
    have l : r.Live y := r.liveU (r.prev_live x)
    have a : r.tag (r.prev x) = P (r.tag x) := r.prev_tag g
    have b : r.tag y = N (r.nbr x) := by
      rw [show y = r.next (r.R x) from r.across_arc x,r.next_tag (r.liveR g)]; rfl
    have d : r.R y = r.prev x := r.RU _
    have m : r.prev y = r.R x := by
      rw [show y = r.next (r.R x) from r.across_arc x,r.prev_next (r.liveR g)]
    have p := h.arc (r.nbr x) (r.tag x) (r.nbr (r.R x)) (r.tag (r.U x))
      (r.nbr (r.prev x)) (r.tag (r.U y)) (r.meets g) (r.meets (r.liveR g)) (r.compat g)
      (a ▸ r.meets (r.prev_live x)) (b ▸ r.compat l)
    rw [r.mate_live g,r.cost_live w g,r.cost_live w l,r.rent_live w g,r.rent_live w l,
      m,d,show r.nbr y = P (r.tag x) by rw [nbr,d,a],b]
    exact p

theorem rent_formula {x p q : T} (h : r.Live x) (hp : r.Live p)
    (f : r.next p = x) (g : r.next x = q) :
    r.rent w x = w.A (r.nbr p) (r.nbr x) (r.tag x) (N (r.nbr q)) := by
  have j : r.prev x = p := by rw [← f,r.prev_next hp]
  rw [r.rent_live w h,j,r.around_arc h,g,r.next_tag (r.liveR (g ▸ r.next_live x))]
  rfl

theorem rent4 (h : FaceProof w) (x a b c : T) (bs : base4 (r.tag x))
    (f : r.next x = a) (g : r.next a = b) (j : r.next b = c) (k : r.next c = x) :
    r.rent w x + r.rent w a + r.rent w b + r.rent w c ≤ 28 := by
  have hx : r.Live x := k ▸ r.next_live c
  have ha : r.Live a := f ▸ r.next_live x
  have hb : r.Live b := g ▸ r.next_live a
  have hc : r.Live c := j ▸ r.next_live b
  have i₁ := r.next_tag hx
  have i₂ := r.next_tag ha
  have i₃ := r.next_tag hb
  rw [f] at i₁
  rw [g,i₁] at i₂
  rw [j,i₂] at i₃
  rw [r.rent_formula w hx hc k f,r.rent_formula w ha hx f g,r.rent_formula w hb ha g j,
    r.rent_formula w hc hb j k,i₁,i₂,i₃]
  exact h.four _ _ _ _ _ bs (r.meets hx) (i₁ ▸ r.meets ha)
    (i₂ ▸ r.meets hb) (i₃ ▸ r.meets hc)

theorem rent5 (h : FaceProof w) (x a b c d : T) (bs : base5 (r.tag x))
    (f : r.next x = a) (g : r.next a = b) (j : r.next b = c) (k : r.next c = d)
    (l : r.next d = x) :
    r.rent w x + r.rent w a + r.rent w b + r.rent w c + r.rent w d ≤ 39 := by
  have hx : r.Live x := l ▸ r.next_live d
  have ha : r.Live a := f ▸ r.next_live x
  have hb : r.Live b := g ▸ r.next_live a
  have hc : r.Live c := j ▸ r.next_live b
  have hd : r.Live d := k ▸ r.next_live c
  have i₁ := r.next_tag hx
  have i₂ := r.next_tag ha
  have i₃ := r.next_tag hb
  have i₄ := r.next_tag hc
  rw [f] at i₁
  rw [g,i₁] at i₂
  rw [j,i₂] at i₃
  rw [k,i₃] at i₄
  rw [r.rent_formula w hx hd l f,r.rent_formula w ha hx f g,r.rent_formula w hb ha g j,
    r.rent_formula w hc hb j k,r.rent_formula w hd hc k l,i₁,i₂,i₃,i₄]
  exact h.five _ _ _ _ _ _ bs (r.meets hx) (i₁ ▸ r.meets ha)
    (i₂ ▸ r.meets hb) (i₃ ▸ r.meets hc) (i₄ ▸ r.meets hd)

noncomputable def total5 (x : T) :=
  r.rent w x + r.rent w (r.F x) + r.rent w (r.F (r.F x)) +
  r.rent w (r.F (r.F (r.F x))) + r.rent w (r.F (r.F (r.F (r.F x))))

def start (s : Slot) : Bool := s=0 || s=6

set_option maxHeartbeats 800000 in
theorem positions : ∀ s m, start s →
    suppressed m s = false ∧ suppressed m (succ s) = false ∧
    suppressed m (succ (succ (succ (succ s)))) = false ∧
    ((base5 (tagOf m s) ∧ suppressed m (succ (succ s)) = false ∧
      suppressed m (succ (succ (succ s))) = false) ∨
     (base4 (tagOf m s) ∧ suppressed m (succ (succ s)) = true ∧
      suppressed m (succ (succ (succ s))) = false) ∨
     (base4 (tagOf m s) ∧ suppressed m (succ (succ s)) = false ∧
      suppressed m (succ (succ (succ s))) = true)) := by
  unfold base4 base5
  decide +kernel

theorem initial (h : FaceProof w) (x : T) (gs : start (r.S x)) :
    r.total5 w x ≤ 39 := by
  let a := r.F x
  let b := r.F a
  let c := r.F b
  let d := r.F c
  have prop : r.small x = false ∧ r.small a = false ∧ r.small d = false ∧
      ((base5 (r.tag x) ∧ r.small b = false ∧ r.small c = false) ∨
       (base4 (r.tag x) ∧ r.small b = true ∧ r.small c = false) ∨
       (base4 (r.tag x) ∧ r.small b = false ∧ r.small c = true)) := by
    have same (y) := (r.consistent y).2.symm
    simp only [a,b,c,d,same,r.mode_F,r.move,tag]
    exact positions _ _ gs
  obtain ⟨x₀,a₀,d₀,p⟩ := prop
  have step (u) (e : r.small (r.F u) = false) : r.next u = r.F u := by simp [next,e]
  have sk (u) (e : r.small (r.F u) = true) : r.next u = r.F (r.F u) := by simp [next,e]
  have last : r.next d = x := by
    have loc : r.F d = x := r.five x
    rw [next,loc,x₀]; rfl
  change r.rent w x + r.rent w a + r.rent w b + r.rent w c + r.rent w d ≤ 39
  rcases p with ⟨i,j,k⟩|⟨i,j,k⟩|⟨i,j,k⟩
  · exact r.rent5 w h x a b c d i (step _ a₀) (step _ j) (step _ k) (step _ d₀) last
  · have m := r.rent4 w h x a c d i (step _ a₀) (sk _ j) (step _ d₀) last
    have y : r.rent w b = 11 := by simp [rent,j]
    omega
  · have m := r.rent4 w h x a b d i (step _ a₀) (step _ j) (sk _ k) last
    have y : r.rent w c = 11 := by simp [rent,k]
    omega

theorem invariant (x : T) : r.total5 w (r.F x) = r.total5 w x := by
  unfold total5
  rw [r.five]
  omega

theorem each_face (h : FaceProof w) (x : T) : r.total5 w x ≤ 39 := by
  have a : start (r.S x) ∨ start (r.S (r.F x)) ∨ start (r.S (r.F (r.F x))) ∨
      start (r.S (r.F (r.F (r.F x)))) ∨ start (r.S (r.F (r.F (r.F (r.F x))))) := by
    simp only [r.move]
    exact (by decide : ∀ s, start s ∨ start (succ s) ∨ start (succ (succ s)) ∨
      start (succ (succ (succ s))) ∨ start (succ (succ (succ (succ s))))) _
  rcases a with j|j|j|j|j <;> simpa only [r.invariant] using r.initial w h _ j

end Surface
end Class21
