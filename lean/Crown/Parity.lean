import Crown.Reduced
/-! A parity cut in a pair of triangulations. No topological separation
theorem is required. A parity dependency gives the two sides. -/
namespace Crown.Frame
open List Col
open Class12 (D Row Rows Paint par par_perm Integral Exact roll roll_perm
  Motion Rotates Rotations on_set injective_on map_extends nodup_cons_parts
  row_sub allperm par_point par_map par_xor par_agree)
variable {d : Job} {F : Frame d} {u : F.Names} {P Q : Rows} {r s : Row} {n : Int}


def Flat (P : Rows) (X : Paint) := ∀ r ∈ P, par X r = false

theorem flat_xor {X Y} (p : Flat P X) (q : Flat P Y) :
    Flat P (fun d => X d ^^ Y d) :=
  fun r h => by rw [par_xor,p r h,q r h]; rfl

theorem select_par {l : Row}
    (dep : ∀ X, Flat P X -> Flat Q X -> par X l = false) :
    ∃ A B, P.Perm (A++B) ∧ ∀ X, Flat Q X -> par X A.flatten = par X l := by
  induction P generalizing l with
  | nil =>
    exact ⟨[],[],.nil,fun X h => (dep X (by simp [Flat]) h).symm⟩
  | cons r P ih =>
    by_cases e : ∀ X, Flat P X -> Flat Q X -> par X l = false
    · obtain ⟨A,B,pr,t⟩ := ih e
      exact ⟨A,r::B,((pr.cons r).trans perm_middle.symm),t⟩
    have ex : ∃ X, Flat P X ∧ Flat Q X ∧ par X l = true := by
      apply Classical.byContradiction
      intro no
      apply e
      intro X p q
      cases k : par X l
      · rfl
      · exact (no ⟨X,p,q,k⟩).elim
    obtain ⟨Y,py,qy,t⟩ := ex
    have g : par Y r = true := by
      cases f : par Y r
      · have b := dep Y (forall_mem_cons.mpr ⟨f,py⟩) qy
        rw [t] at b
        contradiction
      · rfl
    have d : ∀ X, Flat P X -> Flat Q X -> par X (r++l) = false := by
      intro X p q
      rw [Class12.par_append]
      cases f : par X r
      · rw [dep X (forall_mem_cons.mpr ⟨f,p⟩) q]; rfl
      · have h := dep (fun i => X i ^^ Y i)
          (forall_mem_cons.mpr ⟨by rw [par_xor,f,g];rfl,flat_xor p py⟩) (flat_xor q qy)
        rw [par_xor,t] at h
        cases k : par X l <;> rw [k] at h <;> first | rfl | contradiction
    obtain ⟨A,B,pr,t⟩ := ih d
    refine ⟨r::A,B,pr.cons r,?_⟩
    intro X f
    rw [flatten_cons,Class12.par_append,t X f,Class12.par_append]
    cases par X r <;> cases par X l <;> rfl

def Boundary (A B : Rows) (a b : D) :=
  ∀ X, (par X A.flatten ^^ par X B.flatten) = (X a ^^ X b)

theorem split_bias {a b : D} (dep : ∀ X, Flat P X -> Flat Q X -> X a = X b) :
    ∃ A B C E, P.Perm (A++B) ∧ Q.Perm (C++E) ∧ Boundary A C a b := by
  obtain ⟨A,B,p,h⟩ := select_par (P:=P) (Q:=Q) (l:=[a,b]) (fun X hp hq => by
    simp [par,dep X hp hq])
  obtain ⟨C,E,q,g⟩ := select_par (P:=Q) (Q:=[]) (l:=A.flatten++[a,b]) (fun X v _ => by
    rw [Class12.par_append,h X v,Bool.xor_self])
  refine ⟨A,B,C,E,p,q,?_⟩
  intro X
  rw [g X (by simp [Flat]),Class12.par_append]
  simp only [par,Bool.xor_false]
  cases par X A.flatten <;> cases X a <;> cases X b <;> rfl

theorem Boundary.other {A B C E : Rows} {a b : D} (h : Boundary A C a b)
    (p : (A++B).flatten.Perm (C++E).flatten) : Boundary B E a b := by
  intro X
  rw [<-h X]
  have r := par_perm p X
  rw [flatten_append,flatten_append,Class12.par_append,Class12.par_append] at r
  revert r
  generalize par X A.flatten = u
  generalize par X B.flatten = v
  generalize par X C.flatten = w
  generalize par X E.flatten = z
  cases u <;> cases v <;> cases w <;> cases z <;> decide

def mark (a : D) : Paint := fun i => if i=a then true else false

theorem mark_mem {l : Row} (nd : l.Nodup) (a : D) :
    par (mark a) l = decide (a ∈ l) := by
  by_cases h : a ∈ l
  · unfold mark
    rw [par_point a true nd h,decide_eq_true h]
  · rw [decide_eq_false h]
    apply Class12.par_zero
    intro i hi
    unfold mark
    exact ite_eq_right (fun (e : i=a) => h (e ▸ hi))

theorem Boundary.mem {A C : Rows} {a b : D} (h : Boundary A C a b)
    (nd : A.flatten.Nodup) (ne : C.flatten.Nodup) (t : D) :
    (decide (t ∈ A.flatten) ^^ decide (t ∈ C.flatten)) =
      (decide (t=a) ^^ decide (t=b)) := by
  have m := h (mark t)
  rw [mark_mem nd,mark_mem ne] at m
  simpa [mark,eq_comm] using m

end Crown.Frame
