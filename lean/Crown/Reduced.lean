import Crown.Cancel
/-! Minimality excludes cancellation in either class. -/
namespace Crown.Frame
open List Col
open Class12 (D Row Rows Paint par par_perm Integral Exact roll roll_perm
  Motion Rotates Rotations on_set injective_on map_extends nodup_cons_parts
  row_sub allperm par_point par_map par_xor par_agree)
variable {d : Job} {F : Frame d} {u : F.Names} {P Q : Rows} {r s : Row} {n : Int}


theorem pluck {α} {x : α} {l : List α} (h : x ∈ l) :
    ∃ t, l.Perm (x::t) := by
  obtain ⟨s,t,rfl⟩ := mem_iff_append.mp h
  exact ⟨_,perm_middle⟩

theorem Minimal.reduced (M : Minimal u P Q n) (hf : F.Separated)
    (a : r ∈ P) (b : s ∈ Q) {e} (hr : e ∈ r) (hs : e ∈ s) :
    F.label (r.map u) ≠ F.label (s.map u) := by
  intro eq
  obtain ⟨p,h⟩ := pluck a
  obtain ⟨q,k⟩ := pluck b
  have m := M.reorder h k
  obtain ⟨r',t,w⟩ := cancel_pair hf m.toMapPair hr hs eq
  have bad := m.small t m.nonzero
  simp only [price,weight2,w,leCost] at bad
  have wcons (c : Ink -> Nat) (i : Row) (z : Rows) :
      weight u c (i::z) = c (F.label (i.map u)) + weight u c z := rfl
  rw [wcons,wcons,wcons,wcons] at bad
  have pos : forall (d : Job) s, 1 <= (cost d s).1 + (cost d s).2 := by
    intro j l
    cases j <;> cases l <;> decide
  have v := pos d (F.label (r.map u))
  omega

/-- Choosing least values only needs well-foundedness of the natural numbers. -/
theorem choose_least {α : Type} (f : α -> Nat) (p : α -> Prop)
    (ex : ∃ a, p a) : ∃ a, p a ∧ ∀ b, p b -> f a <= f b := by
  obtain ⟨a,h⟩ := ex
  induction a using (measure f).wf.induction with
  | h x ih =>
    by_cases g : ∀ b, p b -> f x <= f b
    · exact ⟨x,h,g⟩
    obtain ⟨y,k⟩ := Classical.not_forall.mp g
    have hy : p y := Classical.byContradiction (fun ne => k (fun h => (ne h).elim))
    have hn : ¬ f x <= f y := fun h => k (fun _ => h)
    exact ih y (show f y < f x by omega) hy

structure Witness (F : Frame d) where
  u : F.Names
  pos : Rows
  neg : Rows
  n : Int
  map : F.MapPair u pos neg n
  nz : n ≠ 0

def Witness.minimal (w : Witness F) := Minimal w.u w.pos w.neg w.n

theorem minimize (z : Witness F) : ∃ w : Witness F, w.minimal := by
  let f := fun w : Witness F => price w.u w.pos w.neg
  obtain ⟨a,_,ha⟩ := choose_least (fun w => (f w).1) (fun _ => True) ⟨z,trivial⟩
  obtain ⟨b,hb,t⟩ := choose_least (fun w => (f w).2)
    (fun w => (f w).1 = (f a).1) ⟨a,rfl⟩
  refine ⟨b,b.map,b.nz,?_⟩
  intro u P Q n k ne
  let c : Witness F := ⟨u,P,Q,n,k,ne⟩
  change leCost (f b) (f c)
  have hc := ha c trivial
  by_cases h : (f c).1 = (f a).1
  · exact Or.inr ⟨hb.trans h.symm,t c h⟩
  · exact Or.inl (by omega)

end Crown.Frame
