import Crown.Fill

/-! Splitting a polygon along a fresh chain preserves exactness
in both directions, even with identifications in the original polygon. -/
namespace Crown.Frame
open List Col
open Class12 (D Row Rows Paint par par_perm Integral Exact roll roll_perm
  Motion Rotates Rotations on_set injective_on map_extends nodup_cons_parts
  row_sub allperm par_point par_map par_xor par_agree)
variable {d : Job} {F : Frame d} {u : F.Names} {P Q : Rows} {r s : Row} {n : Int}

namespace Loop
variable {α : Type} {a b c : Ray} {L M N : Loop} {K J : Loops}
variable {X V : Paint} {f : Ray -> α} {v w : α}

theorem par_glue (X : Paint) :
    par X (edges (L++back M)) = false ↔ par X (edges L) = par X (edges M) := by
  rw [edges_app,Class12.par_append,par_back]
  cases par X (edges L) <;> cases par X (edges M) <;> decide

theorem split_plan (f : Fresh M ((L++N)::K))
    (p : Plan ((L++N)::K)) : Plan ((L++back M)::(M++N)::K) := by
  intro X h
  rw [clear_cons,clear_cons,par_glue] at h
  obtain ⟨e,b,c⟩ := h
  obtain ⟨V,u⟩ := p X (clear_cons.mpr ⟨by
    rw [edges_app,Class12.par_append,e,<-Class12.par_append,<-edges_app,b],c⟩)
  rw [fills_cons,closed_app] at u
  obtain ⟨⟨s,t,l,m⟩,z⟩ := u
  obtain ⟨W,k,q⟩ := redraw l f e
  have a := q (L++N) mem_cons_self
  have g : Path (atRay X W) s L t := (agree (g:=atRay X V) (fun i hi =>
    at_match i rfl (a i (by rw [edges_app];exact mem_append_left _ hi)))).mpr l
  have n : Path (atRay X W) t N s := (agree (g:=atRay X V) (fun i hi =>
    at_match i rfl (a i (by rw [edges_app];exact mem_append_right _ hi)))).mpr m
  refine ⟨W,fills_cons.mpr ⟨closed_app.mpr ⟨s,t,g,path_back.mpr k⟩,
    fills_cons.mpr ⟨closed_app.mpr ⟨s,t,k,n⟩,?_⟩⟩⟩
  intro r hr
  exact (agree_closed (g:=atRay X V) (fun i hi =>
    at_match i rfl (q r (mem_cons_of_mem _ hr) i hi))).mpr (z _ hr)

theorem color_new (f : Fresh M K) (m : M ≠ []) (X : Paint) (b : Bool) :
    ∃ Y, par Y (edges M) = b ∧ ∀ r ∈ K, ∀ i ∈ edges r, Y i = X i := by
  obtain ⟨a,t,rfl⟩ := exists_cons_of_ne_nil m
  let v := b ^^ par X (edges t)
  let Y : Paint := fun i => if i=a.1 then v else X i
  have e (i) (h : i ≠ a.1) : Y i = X i := ite_eq_right h
  have k := (nodup_cons.mp f.1).1
  refine ⟨Y,?_,?_⟩
  · rw [edges_cons,par,par_agree (Y:=X) (l:=edges t)
      (fun i hi => e i (fun l => k (l ▸ hi)))]
    simp [Y,v]
  · intro r hr i hi
    exact e _ (fun l => f.2 a.1 mem_cons_self r hr (l ▸ hi))

theorem merge_plan (f : Fresh M ((L++N)::K)) (m : M ≠ [])
    (p : Plan ((L++back M)::(M++N)::K)) : Plan ((L++N)::K) := by
  intro X h
  obtain ⟨Y,a,e⟩ := color_new f m X (par X (edges L))
  have l := e _ mem_cons_self
  rw [edges_app] at l
  have u : par Y (edges L) = par X (edges L) :=
    par_agree (fun _ hi => l _ (mem_append_left _ hi))
  have v : par Y (edges N) = par X (edges N) :=
    par_agree (fun _ hi => l _ (mem_append_right _ hi))
  have g : Clear ((L++back M)::(M++N)::K) Y := by
    rw [clear_cons,clear_cons,par_glue]
    rw [clear_cons] at h
    refine ⟨u.trans a.symm,?_,?_⟩
    · rw [edges_app,Class12.par_append,a,v,<-Class12.par_append,<-edges_app,h.1]
    · intro r hr
      rw [par_agree (e _ (mem_cons_of_mem _ hr)),h.2 r hr]
  obtain ⟨V,b⟩ := p Y g
  rw [fills_cons,fills_cons] at b
  have d : Fills ((L++N)::K) Y V :=
    fills_cons.mpr ⟨closed_merge m b.1 b.2.1,b.2.2⟩
  refine ⟨V,fun r hr => ?_⟩
  exact (agree_closed (f:=atRay Y V) (fun i hi => at_match i (e _ hr _ hi) rfl)).mp (d _ hr)

end Loop
end Crown.Frame
