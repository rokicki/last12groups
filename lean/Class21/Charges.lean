import Class21.Kernel
/-!
The obstruction to a finite set of elements is integral. If closed insertion
histories always have charge zero, the unit charge on one lifted face would
be the coboundary of integer values on directed edges. Summing over a
hypothetical finite kernel gives an insoluble system of four equations.
-/
namespace Class21
open List

def Consistent := ∀ n, Join Lift [] [] n → n = 0

noncomputable def rep (g : K) := Classical.choose (Quotient.exists_rep g)
@[simp] theorem pt_rep (g : K) : pt (rep g) = g :=
  Classical.choose_spec (Quotient.exists_rep g)
@[simp] theorem act_rep (g : K) : act one (rep g) = g := by
  simp [one]

noncomputable def route (g : K) := trace one (rep g)

theorem edge_join (g : K) (x : L) :
    ∃ z, Join Lift (route g ++ [(g,x)]) (route (step g x)) z := by
  have eq : pt (rep g++[x]) = pt (rep (step g x)) := by
    change step (pt (rep g)) x = _
    rw [pt_rep,pt_rep]
  simpa [route,trace] using same_lift eq one

noncomputable def value (g : K) (x : L) : Int := Classical.choose (edge_join g x)

noncomputable def integral (g : K) : List L → Int
  | [] => 0
  | x::w => value g x + integral (step g x) w

theorem route_join (g : K) (w : List L) :
    Join Lift (route g ++ trace g w) (route (act g w)) (integral g w) := by
  induction w generalizing g with
  | nil => simpa [trace,integral,act] using (Join.refl (R:=Lift) (route g))
  | cons e w ih =>
    have j : Join Lift (route g ++ [(g,e)]) (route (step g e)) (value g e) :=
      Classical.choose_spec (edge_join g e)
    simpa [trace,integral,act] using ((j.append (trace (step g e) w)).trans (ih (step g e)))

/-- Closing a path by its inverse permits consistency to be applied at
    arbitrary base words. No lifting assumption is required of the prefix. -/
theorem erase_route (g : K) (w : List L) :
    ∃ z, Join Lift [] (trace g w ++ z) 0 := by
  induction w generalizing g with
  | nil => exact ⟨[],.refl []⟩
  | cons e w ih =>
    obtain ⟨z,hz⟩ := ih (step g e)
    refine ⟨z ++ [(step g e,bar e)],?_⟩
    have a := Join.rule (Lift.bigon g e)
    have b := hz.context [(g,e)] [(step g e,bar e)]
    simp only [nil_append,cons_append] at b
    simpa [trace] using a.trans b

theorem charged (h : Consistent) (g : K) {w : List L} {n : Int}
    (law : Lift (trace g w) n) (eq : act g w = g) :
    integral g w = -n := by
  have a := (Join.rule law).context (route g) []
  simp only [append_nil] at a
  have b := route_join g w
  rw [eq] at b
  obtain ⟨z,hz⟩ := erase_route one (rep g)
  change Join Lift [] (route g ++ z) 0 at hz
  have k := h _ ((hz.trans ((a.trans b).append z)).trans hz.symm)
  omega

theorem value_neg (h : Consistent) (g : K) (i : I) :
    value (step g (pos i)) (neg i) = -(value g (pos i)) := by
  have k := charged h g (Lift.bigon g (pos i)) (undo _ _)
  simp only [integral,bar_pos] at k
  omega

theorem permInt {α} {u v : List α} (p : u.Perm v) (f : α → Int) :
    (u.map f).sum = (v.map f).sum := by
  induction p <;> simp [*, Int.add_left_comm]

theorem thin {α} (l : List α) : ∃ t : List α, t.Nodup ∧ ∀ a, a ∈ t ↔ a ∈ l := by
  induction l with
  | nil => exact ⟨[],by simp⟩
  | cons a l ih =>
    obtain ⟨t,nd,h⟩ := ih
    by_cases e : a ∈ t
    · exact ⟨t,nd,fun b => by simp only [mem_cons,← h]; grind⟩
    · exact ⟨a::t,nodup_cons.mpr ⟨e,nd⟩, by simp [h]⟩

structure FiniteKernel (l : List K) : Prop where
  nd : l.Nodup
  full : ∀ g, g ∈ l

theorem FiniteKernel.perm {l} (fin : FiniteKernel l) (e : L) :
    (l.map (fun g => step g e)).Perm l := by
  have nd := Pairwise.map (fun g => step g e) (S := (· ≠ ·))
    (fun _ _ hn h => hn (step_inj _ h)) fin.nd
  apply (perm_ext_iff_of_nodup nd fin.nd).mpr
  intro g
  exact ⟨fun _ => fin.full g, fun _ => mem_map.mpr
    ⟨step g (bar e),fin.full _,by simpa only [barbar] using undo g (bar e)⟩⟩

def total {A} (l : List A) (f : A → Int) := (l.map f).sum

theorem total_add {A} (l : List A) (f g : A → Int) :
    total l (fun a => f a + g a) = total l f + total l g := by
  induction l with
  | nil => simp [total]
  | cons a l ih =>
    simp only [total,map_cons,sum_cons] at *
    omega

theorem total_neg {A} (l : List A) (f : A → Int) :
    total l (fun a => -f a) = - total l f := by
  induction l with
  | nil => simp [total]
  | cons a l ih =>
    simp only [total,map_cons,sum_cons] at *
    omega

theorem trans_sum {l} (fin : FiniteKernel l) (x : L) (f : K → Int) :
    total l (fun g => f (step g x)) = total l f := by
  simpa only [total,map_map,Function.comp_def] using permInt (fin.perm x) f

noncomputable def edgeTotal (l : List K) (x : L) := total l (fun g => value g x)

theorem neg_sum (h : Consistent) {l} (fin : FiniteKernel l) (i : I) :
    edgeTotal l (neg i) = -(edgeTotal l (pos i)) := by
  unfold edgeTotal
  rw [← trans_sum fin (pos i) (fun g => value g (neg i))]
  simp only [value_neg h]
  exact total_neg _ _

@[simp] theorem map_zeros {A} (l : List A) : (l.map (fun _ => (0:Int))).sum = 0 := by
  induction l <;> simp [*]

theorem total_integral {l} (fin : FiniteKernel l) (w : List L) :
    total l (fun g => integral g w) = (w.map (edgeTotal l)).sum := by
  induction w with
  | nil => simp [integral,total]
  | cons e w ih =>
    simp only [integral,map_cons,sum_cons]
    rw [total_add,trans_sum fin e (fun g => integral g w),ih]
    rfl

theorem total_toll {l} (fin : FiniteKernel l) (s : I) :
    total l (fun g => toll g s) = if s=0 then 1 else 0 := by
  classical
  obtain ⟨u,v,h⟩ := mem_iff_append.mp (fin.full one)
  subst l
  have p : (u++one::v).Perm (one::(u++v)) := perm_middle
  have ne := (nodup_cons.mp (p.nodup_iff.mp fin.nd)).1
  have eq : (u++v).map (fun g => toll g s) = (u++v).map (fun _ => (0:Int)) := by
    apply map_inj_left.mpr
    intro g hg
    have diff : g ≠ one := fun h => ne (h ▸ hg)
    simp [toll,diff]
  unfold total
  rw [permInt p,map_cons,sum_cons,eq]
  simp [toll]

theorem finite_eq (h : Consistent) {l} (fin : FiniteKernel l) (s : I) :
    edgeTotal l (pos (s+2)) - edgeTotal l (pos (s+1)) - edgeTotal l (pos (s+3)) =
      if s=0 then -1 else 0 := by
  have f : (fun g => integral g (pent s)) = (fun g => -toll g s) :=
    funext (fun g => charged h g (.pentagon g s) (act_pent g s))
  have g := total_integral fin (pent s)
  rw [f,total_neg,total_toll fin] at g
  simp only [pent,map_cons,map_nil,sum_cons,sum_nil,neg_sum h fin] at g
  by_cases hs : s=0 <;> simp [hs] at g ⊢ <;> omega

theorem kernel_infinite (h : Consistent) (l : List K) : ¬ (∀ g, g ∈ l) := by
  intro e
  obtain ⟨t,nd,ht⟩ := thin l
  have fin : FiniteKernel t := ⟨nd,fun g => (ht g).mpr (e g)⟩
  let f (i : I) := edgeTotal t (pos i)
  have h0 : f 2 - f 1 - f 3 = -1 := finite_eq h fin 0
  have h1 : f 3 - f 2 - f 0 = 0 := finite_eq h fin 1
  have h2 : f 0 - f 3 - f 1 = 0 := finite_eq h fin 2
  have h3 : f 1 - f 0 - f 2 = 0 := finite_eq h fin 3
  omega

end Class21
