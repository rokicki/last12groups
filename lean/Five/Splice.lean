import Crown.Reduced

/-! Delete two corresponding triangles from disjoint spheres and splice
their remaining sides. Each component supplies one free potential bit. -/
namespace Crown.Frame
open List Col
open Class12 (D Row Rows Paint par par_perm Integral Exact roll roll_perm
  Motion Rotates Rotations on_set injective_on map_extends nodup_cons_parts
  row_sub allperm par_point par_map par_xor par_agree)
variable {d : Job} {F : Frame d} {u : F.Names} {P Q : Rows} {r s : Row} {n : Int}

variable {A B : Rows} {x y : Row} {f : D → D}

theorem change_potential {X V W : Paint} (k : Bool) (h : Integral X V r)
    (e : ∀ i ∈ r, W i = (V i ^^ k)) : Integral X W r := by
  have m : (roll r).map W = (roll r).map (fun i => V i ^^ k) :=
    map_inj_left.mpr fun i hi => e i ((roll_perm r).subset hi)
  unfold Integral
  unfold Integral at h
  rw [m,show (roll r).map (fun i => V i ^^ k) = ((roll r).map V).map (· ^^ k) by
    rw [map_map];rfl,h,map_map]
  refine map_inj_left.mpr (fun i hi => ?_)
  simp only [Function.comp_apply,e _ hi]
  cases V i <;> cases X i <;> cases k <;> rfl

theorem Switch.splice (s : Switch u x y f)
    (M : F.MapPair u (x::P) Q n) (N : F.MapPair u A (y::B) 0)
    (apart : ((x::P : Rows).flatten ++ A.flatten).Nodup) :
    Exact (P++A) ((Q++B).map (map f)) := by
  have sq := M.pos x mem_cons_self
  obtain ⟨_,_,dx⟩ := nodup_cons_parts
      (show (x::(P++A) : Rows).flatten.Nodup by
        simpa only [flatten_cons,flatten_append,append_assoc] using apart)
  have other := ((M.pair.append N.pair).nodup_iff.mp apart)
  have nd := ((show (Q ++ (y::B)).Perm (y::(Q++B)) from perm_middle).flatten.nodup_iff.mp
    (show (Q ++ (y::B)).flatten.Nodup by rwa [flatten_append]))
  obtain ⟨_,_,dy⟩ := nodup_cons_parts nd
  have dj (i) (a : i ∈ A.flatten) : i ∉ (x::P : Rows).flatten :=
    fun b => (nodup_append.mp apart).2.2 _ b _ a rfl
  intro X xp xq
  let Y : Paint := fun i => if i ∈ x then X (f i) else X i
  have sym (e) : Y (f e) = Y e := by
    by_cases p : e ∈ x
    · by_cases r : f e ∈ x
      · have k := s.fixed sq r (s.forward p)
        have z : f e = e := k.symm.trans (s.inv e)
        rw [z]
      · simp [Y,p,r]
    by_cases q : e ∈ y
    · simp [Y,p,s.backward q,s.inv]
    rw [s.out _ p q]
  have left (r) (h : r ∈ P++A) (i) (hi : i ∈ r) : Y i = X i :=
    ite_eq_right (fun h' => dx i h' (row_sub h hi))
  have right (r) (h : r ∈ Q++B) (i) (hi : i ∈ r) : Y i = X (f i) := by
    by_cases p : i ∈ x
    · simp [Y,p]
    simp [Y,p,s.out _ p (fun h' => dy i h' (row_sub h hi))]
  have l (r) (h : r ∈ P++A) : par Y r = false := (par_agree (left r h)).trans (xp r h)
  have k (r) (h : r ∈ Q++B) : par Y r = false := by
    rw [par_agree (Y := X ∘ f) (right r h), ← par_map]
    exact xq _ (mem_map_of_mem h)
  rw [forall_mem_append] at l k
  have px := par_perm M.pair Y
  rw [flatten_cons,Class12.par_append,Class12.par_flat l.1,Class12.par_flat k.1,
    Bool.xor_false] at px
  have py : par Y y = false := by
    rw [← s.xy,par_map,show Y ∘ f = Y from funext sym,px]
  obtain ⟨U,up,uq⟩ := M.plan Y (forall_mem_cons.mpr ⟨px,l.1⟩) k.1
  obtain ⟨W,wp,wq⟩ := N.plan Y l.2 (forall_mem_cons.mpr ⟨py,k.2⟩)
  obtain ⟨a,hx⟩ : ∃ a, a ∈ x := by
    obtain ⟨a,b,c,_,_,e,_⟩ := sq.raw
    exact ⟨a,e.symm ▸ mem_cons_self⟩
  let t := W (f a) ^^ U a
  let V : Paint := fun i => if i ∈ (x::P : Rows).flatten then U i else W i ^^ t
  have first (i) (h : i ∈ (x::P : Rows).flatten) : V i = U i := ite_eq_left h
  have second (i) (h : i ∈ A.flatten) : V i = (W i ^^ t) := ite_eq_right (dj _ h)
  have one (r) (h : Integral Y U r) (m : r ⊆ (x::P : Rows).flatten) : Integral Y V r :=
    change_potential false h (fun i hi => by rw [first _ (m hi),Bool.xor_false])
  have two (r) (h : Integral Y W r) (m : r ⊆ A.flatten) : Integral Y V r :=
    change_potential t h (fun i hi => second i (m hi))
  have root (i) (hi : i ∈ x) := row_sub (show x ∈ (x::P) from mem_cons_self) hi
  have mat : Integral Y (V ∘ f) x := by
    have h : Integral Y V (x.map f) := s.xy.symm ▸
      two y (wq _ mem_cons_self) (Subset.trans (row_sub mem_cons_self) N.pair.symm.subset)
    have m := h.pull
    rwa [show Y ∘ f = Y from funext sym] at m
  have agree := sync sq mat (one _ (up _ mem_cons_self) (fun i => root _)) hx
    (show V (f a) = V a by
      rw [first a (root _ hx), second _ (N.pair.symm.subset (row_sub mem_cons_self (s.forward hx)))]
      simp [t])
  have vf (e) : V (f e) = V e := by
    by_cases b : e ∈ x
    · exact agree e b
    by_cases v : e ∈ y
    · exact (congrArg V (s.inv e)).symm.trans (agree _ (s.backward v)) |>.symm
    rw [s.out _ b v]
  refine ⟨V,?_,?_⟩
  · intro r hr
    apply Class12.Integral.agree (Y := Y) _ (left r hr)
    rcases mem_append.mp hr with h|h
    · exact one _ (up r (mem_cons_of_mem _ h)) (row_sub (mem_cons_of_mem _ h))
    · exact two _ (wp r h) (row_sub h)
  · intro r hr
    obtain ⟨r,hm,rfl⟩ := mem_map.mp hr
    apply Class12.Integral.push (Y:=Y) _ (right r hm) vf
    rcases mem_append.mp hm with h|h
    · exact one _ (uq r h) (Subset.trans (row_sub h) M.pair.symm.subset)
    · exact two _ (wq r (mem_cons_of_mem _ h))
        (Subset.trans (row_sub (mem_cons_of_mem _ h)) N.pair.symm.subset)

end Crown.Frame
