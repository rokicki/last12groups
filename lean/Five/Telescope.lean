import Five.Threshold
import Five.Transitions

/-! The potential differences sum to zero on every circuit.
Above degree 24 this proves the price bound by itself. -/
namespace Crown.Frame.Sight
open List Col
variable {α : Type} {u v : Nat} {c : Col} {s t : Tone}

open Class12 (roll)

variable {P : Fees} {C : Registry} {S : Stock} {b : Bundle} {p : Pin} {G : Graph} {e : Line}

variable {s : Loop} {k : Nat} {x y z : Int} {a d i j : Nat}

variable {n : Nat} {l : List Arc} {r : Arc}

open Route (paid loss rise cap)
variable {v : Nat → Int}

theorem indices_zero (n : Nat) : walk (nextN n) 0 n = range n := by
  cases n with
  | zero => rfl
  | succ n =>
    have h := roll_range (n+1)
    rw [range_succ_eq_map,Class12.roll] at h
    have u := (follow h).1
    rw [length_map,length_range] at u
    rw [u,range_succ_eq_map]

theorem Loop.path (c : s.Closed) (h : k<s.n) (P : Fees) (G : Graph) (v : Nat → Int) (n : Nat) :
    Route.way (s.weighted P G k).src
      (((walk (nextN s.n) k n).map (s.weighted P G)).map (reduced v))
      (s.weighted P G (advance (nextN s.n) k n)).src := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    rw [walk,map_cons,map_cons,Route.way,advance,← advance_self (nextN s.n)]
    refine ⟨rfl,?_⟩
    change Route.way (s.weighted P G k).dst _ _
    rw [linked c h];exact ih (nextN_lt h)

theorem Loop.circuit (c : s.Closed) (h : 0<s.n) (P : Fees) (G : Graph) (v : Nat → Int) :
    Route.way (s.weighted P G 0).src ((s.arcs P G).map (reduced v)) (s.weighted P G 0).src := by
  have y := path c h P G v s.n
  rw [(read_turn h).2,indices_zero] at y;exact y

theorem difference (w : Route.way i (l.map (reduced v)) j) :
    loss (l.map (reduced v)) =
      10*unitFee*(l.length:Int) - 13*fees l + v j - v i := by
  induction l generalizing i with
  | nil =>
    have e : i=j := w
    subst j;simp [fees]
  | cons a l ih =>
    rw [map_cons,Route.way] at w
    have e : a.src=i := w.1
    rw [map_cons,Route.loss_cons,ih w.2]
    simp only [reduced,Arc.corrected,Arc.gain,fees,map_cons,sum_cons,length_cons,e,unitFee]
    omega

theorem far_bound {B : Bans} (c : s.Closed) (f : s.Follows G) (e : s.n%2=0)
    (h : 12≤s.n) (u : farTest B (G.expand P))
    (z : s.n ≤ 24 → (((s.arcs P G).map Arc.glyph).map Glyph.step).sum = 0)
    (t : ∀ p q, (s.arcs P G).map Arc.glyph = p++q → noCut B (q++p)) :
    s.expenses P ≤ allowance s.n := by
  let l := s.arcs P G
  let v := Bellman.value (Bellman.credit (G.expand P))
  let r := l.map (reduced v)
  let g := residuals (G.expand P)
  have sub : r ⊆ g := map_subset _ (Loop.arcs_covered c f P)
  have w := Loop.circuit c (by omega) P G v
  have p : paid g := by
    intro a m
    have b := pass_case (Bool.and_eq_true_iff.mp u).1 m
    exact of_decide_eq_true b
  have len : l.length=s.n := by simp [l,Loop.arcs]
  have len' : r.length=s.n := by rw [show r=l.map (reduced v) from rfl,length_map,len]
  have d : loss r = 10*unitFee*(s.n:Int) - 13*s.expenses P := by
    have b := difference w
    rw [s.sum_weighted P G,len] at b
    exact b.trans (by omega)
  have y := (p.sub sub).bounds.1
  by_cases a : s.n≤24
  · apply Classical.byContradiction;intro b
    have h0 : rise r = 0 := by
      simp only [r,l,Route.rise,map_map,Function.comp_def,reduced]
      simpa only [map_map,Function.comp_def] using z a
    have x : loss r < cap r.length := by
      rw [len',d,cap]
      unfold allowance at b
      unfold unitFee at *
      omega
    obtain ⟨p,q,j,k⟩ := Route.detect (l:=r) p w sub h0
      (by rwa [len']) (by rwa [len']) (by rwa [len']) x
    have m : (s.arcs P G).map Arc.glyph = p.map Leg.glyph ++ q.map Leg.glyph := by
      rw [← map_append,← j,map_map];rfl
    have b0 := t _ _ m
    have b1 := pass_case (Bool.and_eq_true_iff.mp u).2 k
    simp [map_append,b0] at b1
  · unfold allowance;unfold unitFee at *;omega

end Crown.Frame.Sight
