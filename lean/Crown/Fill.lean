import Crown.Path

/-! A potential at the start of each positive edge determines the
value at either end of the edge. -/
namespace Crown.Frame
open List Col
open Class12 (D Row Rows Paint par par_perm Integral Exact roll roll_perm
  Motion Rotates Rotations on_set injective_on map_extends nodup_cons_parts
  row_sub allperm par_point par_map par_xor par_agree)
variable {d : Job} {F : Frame d} {u : F.Names} {P Q : Rows} {r s : Row} {n : Int}

namespace Loop
variable {α : Type} {a b c : Ray} {L M N : Loop} {K J : Loops}
variable {X V : Paint} {f : Ray -> α} {v w : α}

def atRay (X V : Paint) (a : Ray) := if a.2 then V a.1 else V a.1 ^^ X a.1

def Clear (K : Loops) (X : Paint) := ∀ L ∈ K, par X (edges L) = false
def Fills (K : Loops) (X V : Paint) := ∀ L ∈ K, Closed (atRay X V) L
def Plan (K : Loops) := ∀ X, Clear K X -> ∃ V, Fills K X V

@[simp] theorem at_rev (X V : Paint) (a : Ray) :
    atRay X V a.rev = (atRay X V a ^^ X a.1) := by
  obtain ⟨i,_|_⟩ := a <;> simp [atRay,Ray.rev]

theorem at_match {Y W : Paint} (i : D) (x : X i = Y i) (v : V i = W i)
    (a : Ray) (k : a.1=i) : atRay X V a = atRay Y W a := by simp [atRay,k,x,v]

theorem ends_bit {s t} (h : Path (atRay X V) s L t) :
    t = (s ^^ par X (edges L)) := by
  induction L generalizing s with
  | nil => simp [par];exact Eq.symm h
  | cons a L ih =>
    rw [path_cons] at h
    rw [ih h.2,edges_cons,par,h.1,at_rev,Bool.xor_assoc]

theorem par_back (X : Paint) (L : Loop) : par X (edges (back L)) = par X (edges L) := by
  rw [edges_back,par_perm (reverse_perm _) X]

@[simp] theorem clear_cons : Clear (L::K) X ↔ par X (edges L) = false ∧ Clear K X :=
  forall_mem_cons

@[simp] theorem fills_cons : Fills (L::K) X V ↔ Closed (atRay X V) L ∧ Fills K X V :=
  forall_mem_cons

theorem plan_perm (t : K.Perm J) (h : Plan K) : Plan J := by
  intro X m
  obtain ⟨V,k⟩ := h X (fun L e => m L (t.subset e))
  exact ⟨V,fun L e => k L (t.symm.subset e)⟩

theorem plan_turn (h : Plan ((L++M)::K)) : Plan ((M++L)::K) := by
  intro X m
  rw [clear_cons,edges_app,Class12.par_append,Bool.xor_comm] at m
  obtain ⟨V,g,t⟩ := (show ∃ V, Closed (atRay X V) (L++M) ∧ Fills K X V from by
    simp only [<-fills_cons]
    apply h
    rwa [clear_cons,edges_app,Class12.par_append])
  exact ⟨V,fills_cons.mpr ⟨rotate.mp g,t⟩⟩

/-- An arbitrary paint along a simple open chain can be integrated
from either bit at the start, without touching any other edges. -/
theorem draw (nd : (edges M).Nodup) (V X : Paint) (s : Bool) :
    ∃ W, Path (atRay X W) s M (s ^^ par X (edges M)) ∧
      ∀ i, i ∉ edges M -> W i = V i := by
  induction M generalizing V s with
  | nil => exact ⟨V,by simp [par],fun _ _ => rfl⟩
  | cons a M ih =>
    rw [edges_cons,nodup_cons] at nd
    let W : Paint := fun i => if i=a.1 then (if a.2 then s else s ^^ X i) else V i
    obtain ⟨U,g,u⟩ := ih nd.2 W (s ^^ X a.1)
    have p : atRay X U a = s := by
      rw [atRay,u _ nd.1]
      cases e : a.2 <;> simp [e,W]
    refine ⟨U,?_,?_⟩
    · rw [path_cons,at_rev,p,edges_cons,par,<-Bool.xor_assoc]
      exact ⟨rfl,g⟩
    · intro i k
      rw [edges_cons,mem_cons] at k
      rw [u _ (fun q => k (Or.inr q))]
      exact ite_eq_right (fun q => k (Or.inl q))

def Fresh (M : Loop) (K : Loops) :=
  (edges M).Nodup ∧ ∀ i ∈ edges M, ∀ r ∈ K, i ∉ edges r

theorem redraw {s t : Bool} (p : Path (atRay X V) s L t)
    (f : Fresh M K) (e : par X (edges L) = par X (edges M)) :
    ∃ W, Path (atRay X W) s M t ∧
      ∀ r ∈ K, ∀ i ∈ edges r, W i = V i := by
  obtain ⟨W,g,z⟩ := draw f.1 V X s
  rw [ends_bit p,e]
  exact ⟨W,g,fun r hr i hi => z _ (fun k => f.2 _ k r hr hi)⟩

end Loop
end Crown.Frame
