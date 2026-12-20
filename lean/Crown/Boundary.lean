import Crown.Parity
/-! An exposed pair of edges has one occurrence on each sign. -/
namespace Crown.Frame
open List Col
open Class12 (D Row Rows Paint par par_perm Integral Exact roll roll_perm
  Motion Rotates Rotations on_set injective_on map_extends nodup_cons_parts
  row_sub allperm par_point par_map par_xor par_agree)
variable {d : Job} {F : Frame d} {u : F.Names} {P Q : Rows} {r s : Row} {n : Int}


variable {A C : Rows} {a b : D}
theorem Boundary.point (h : Boundary A C a b) (p : A.flatten.Nodup) (q : C.flatten.Nodup)
    (ne : a ≠ b) :
    (a ∈ A.flatten ↔ a ∉ C.flatten) ∧ (b ∈ A.flatten ↔ b ∉ C.flatten) ∧
    (∀ i, i ≠ a -> i ≠ b -> (i ∈ A.flatten ↔ i ∈ C.flatten)) := by
  have s := h.mem p q a
  have t := h.mem p q b
  simp only [decide_eq_false ne,decide_eq_false (Ne.symm ne)] at s t
  refine ⟨?_,?_,?_⟩
  · grind
  · grind
  · intro i f g
    have r := h.mem p q i
    rw [decide_eq_false f,decide_eq_false g] at r
    grind

theorem Boundary.symm (h : Boundary A C a b) : Boundary C A a b :=
  fun X => (Bool.xor_comm _ _).trans (h X)

theorem Boundary.flip (h : Boundary A C a b) : Boundary A C b a :=
  fun X => (h X).trans (Bool.xor_comm _ _)

theorem Boundary.one (p : A.flatten.Nodup) (q : C.flatten.Nodup)
    (h : Boundary A C a b) (ne : a ≠ b)
    (s : ∀ r ∈ A, F.Face u r) (t : ∀ r ∈ C, F.Face u r)
    (ep : a ∈ A.flatten) (fp : b ∈ A.flatten) : False := by
  obtain ⟨x,y,z⟩ := h.point p q ne
  have l := x.mp ep
  have r := y.mp fp
  have nd : (a::b::C.flatten).Nodup := by
    rw [nodup_cons,nodup_cons,mem_cons]
    exact ⟨fun f => f.elim ne l,r,q⟩
  have eq : A.flatten.Perm (a::b::C.flatten) := by
    apply (perm_ext_iff_of_nodup p nd).mpr
    intro i
    rw [mem_cons,mem_cons]
    by_cases ha : i=a
    · simp only [ha,ep,eq_self,true_or]
    by_cases hb : i=b
    · simp only [hb,fp,eq_self,true_or,or_true]
    simp only [ha,hb,false_or,z i ha hb]
  have g := eq.length_eq
  rw [length_cons,length_cons,size s,size t] at g
  omega

/-- Directed crossing data for a choice of the two sides of the cut. -/
structure Side (A C : Rows) (a b : D) : Prop where
  pos : a ∈ A.flatten
  noL : a ∉ C.flatten
  neg : b ∈ C.flatten
  noR : b ∉ A.flatten
  other : ∀ i, i ≠ a -> i ≠ b -> (i ∈ A.flatten ↔ i ∈ C.flatten)

theorem Boundary.sides (h : Boundary A C a b) (p : A.flatten.Nodup) (q : C.flatten.Nodup)
    (ne : a ≠ b) (s : ∀ r ∈ A, F.Face u r) (t : ∀ r ∈ C, F.Face u r) :
    Side A C a b ∨ Side A C b a := by
  obtain ⟨x,y,z⟩ := h.point p q ne
  have f := h.one (p:=p) (q:=q) ne s t
  have g := h.symm.one (p:=q) (q:=p) ne t s
  by_cases e : a ∈ A.flatten
  · exact Or.inl ⟨e,x.mp e,by grind,f e,z⟩
  · exact Or.inr ⟨by grind,by grind,by grind,e,fun i w j => z i j w⟩

end Crown.Frame
