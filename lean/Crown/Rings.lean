import Crown.Parallel

/-! Traversing the incoming edge list of a vertex. -/
namespace Crown.Frame
open List Col
open Class12 (D Row Rows Paint par par_perm Integral Exact roll roll_perm
  Motion Rotates Rotations on_set injective_on map_extends nodup_cons_parts
  row_sub allperm par_point par_map par_xor par_agree)
variable {d : Job} {F : Frame d} {u : F.Names} {P Q : Rows} {r s : Row} {n : Int}


variable {α : Type} {r : List α}

theorem turn_to {e : α} {v : α -> α} (a : e ∈ r) (h : r.map v = roll r) :
    ∃ t, r.Perm (e::t) ∧ (e::t).map v = t++[e] := by
  obtain ⟨l,t,rfl⟩ := mem_iff_append.mp a
  refine ⟨t++l,perm_append_comm.trans ?_,?_⟩
  · exact Perm.refl _
  · cases l with
    | nil => simpa [roll] using h
    | cons x l =>
      simp only [map_cons,map_append,cons_append,roll,append_assoc] at h
      have e' : (x::l).map v ++ (e::t).map v = (l++[e]) ++ (t++[x]) := by
        simpa [roll] using h
      obtain ⟨p,q⟩ := append_inj e' (by simp)
      change ((e::t)++(x::l)).map v = _
      rw [map_append,p,q]
      simp

theorem along_aux {v : α -> α} {a b : α} {p : α -> Prop}
    (h : (a::r).map v = r++[b])
    (next : ∀ i ∈ a::r, p i -> p (v i)) (start : p a) :
    ∀ i ∈ a::r, p i := by
  induction r generalizing a with
  | nil => simpa
  | cons j r ih =>
    rw [map_cons,cons_append,cons.injEq] at h
    rw [forall_mem_cons] at next ⊢
    exact ⟨start,ih h.2 next.2 (h.1 ▸ next.1 start)⟩

theorem propagate {v : α -> α} {a : α} {p : α -> Prop} (h : r.map v = roll r)
    (next : ∀ i ∈ r, p i -> p (v i)) (ha : a ∈ r) (start : p a) :
    ∀ i ∈ r, p i := by
  obtain ⟨t,eq,g⟩ := turn_to ha h
  exact (allperm eq).mpr (along_aux g ((allperm eq).mp next) start)

theorem ring_sum_aux {v : α -> α} {a b : α} {i : Col}
    {g : α -> F.G} {f : α -> Int} (h : (a::r).map v = r++[b])
    (next : ∀ j ∈ a::r, F.go (g j) i (f j) = g (v j)) :
    F.go (g a) i ((a::r).map f).sum = g b := by
  induction r generalizing a with
  | nil =>
    have e : v a = b := by simpa using h
    simpa [e] using next a (by simp)
  | cons j r ih =>
    rw [map_cons,cons_append,cons.injEq] at h
    rw [forall_mem_cons] at next
    rw [map_cons,sum_cons,<-F.add,next.1,h.1]
    exact ih h.2 next.2

theorem ring_sum {v : α -> α} {a : α} {i : Col}
    {g : α -> F.G} {f : α -> Int} (h : r.map v = roll r)
    (next : ∀ j ∈ r, F.go (g j) i (f j) = g (v j)) (ha : a ∈ r) :
    F.go (g a) i (r.map f).sum = g a := by
  obtain ⟨t,eq,k⟩ := turn_to ha h
  have sm : (r.map f).sum = ((a::t).map f).sum := by
    generalize (a::t) = L at eq ⊢
    clear k h next ha
    induction eq with
    | nil => rfl
    | cons x _ ih => simp [ih]
    | swap x y l => simp [Int.add_left_comm]
    | trans _ _ g h => exact g.trans h
  rw [sm]
  exact ring_sum_aux k ((allperm eq).mp next)

end Crown.Frame
