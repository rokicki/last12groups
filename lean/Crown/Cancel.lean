import Crown.Minimum
/-! Cancellation at a shared side, adapted from Class21.Cancel.
The two triangles have identical frame data at corresponding edges. -/
namespace Crown.Frame
open List
open Class12 (D Row Rows Paint par par_perm Integral Exact roll roll_perm
  Motion Rotates Rotations on_set injective_on map_extends nodup_cons_parts
  row_sub allperm par_point par_map par_xor par_agree)
variable {d : Job} {F : Frame d} {u : F.Names} {P Q : Rows} {r s : Row} {n : Int}

structure Switch (u : F.Names) (x y : Row) (f : D → D) : Prop where
  lab : ∀ e, u (f e) = u e
  inv : ∀ e, f (f e) = e
  xy : x.map f = y
  yx : y.map f = x
  out : ∀ e, e ∉ x → e ∉ y → f e = e

theorem switch_exists {x y : Row} (eq : x.map u = y.map u)
    (sq : F.Face u x) (nx : x.Nodup) (ny : y.Nodup) : ∃ f, Switch u x y f := by
  have ux := sq.distinct
  have uy : (y.map u).Nodup := eq ▸ ux
  have len : x.length = y.length := by simpa using congrArg length eq
  obtain ⟨g,hg⟩ := map_extends x y nx len
  obtain ⟨k,hk⟩ := map_extends y x ny len.symm
  have gmap (e) (h : e ∈ x) : g e ∈ y := hg ▸ mem_map_of_mem h
  have kmap (e) (h : e ∈ y) : k e ∈ x := hk ▸ mem_map_of_mem h
  have glab : ∀ e ∈ x, u (g e) = u e := by
    have he : x.map (u ∘ g) = x.map u := by rw [← map_map, hg, eq]
    exact map_inj_left.mp he
  have klab : ∀ e ∈ y, u (k e) = u e := by
    have he : y.map (u ∘ k) = y.map u := by rw [← map_map, hk, eq]
    exact map_inj_left.mp he
  let f : D → D := fun e => if e ∈ x then g e else if e ∈ y then k e else e
  have fx (e) (h : e ∈ x) : f e = g e := by simp [f,h]
  have fy (e) (h : e ∈ y) : f e = k e := by
    by_cases hx : e ∈ x
    · exact (fx e hx).trans ((injective_on uy (gmap e hx) h (glab e hx)).trans
        (injective_on ux hx (kmap e h) (klab e h).symm))
    · simp [f,hx,h]
  have outside (e) (hx : e ∉ x) (hy : e ∉ y) : f e = e := by simp [f,hx,hy]
  refine ⟨f,?_,?_,(map_inj_left.mpr fx).trans hg,(map_inj_left.mpr fy).trans hk,outside⟩
  · intro e
    by_cases hx : e ∈ x
    · rw [fx e hx, glab e hx]
    by_cases hy : e ∈ y
    · rw [fy e hy, klab e hy]
    rw [outside e hx hy]
  · intro e
    by_cases hx : e ∈ x
    · have h := gmap e hx
      rw [fx e hx,fy _ h]
      exact injective_on ux (kmap _ h) hx ((klab _ h).trans (glab _ hx))
    by_cases hy : e ∈ y
    · have h := kmap e hy
      rw [fy e hy,fx _ h]
      exact injective_on uy (gmap _ h) hy ((glab _ h).trans (klab _ hy))
    rw [outside _ hx hy, outside _ hx hy]

namespace Switch
variable {x y : Row} {f : D → D}

theorem forward (s : Switch u x y f) {e} (h : e ∈ x) : f e ∈ y := by
  rw [← s.xy]
  exact mem_map_of_mem h

theorem backward (s : Switch u x y f) {e} (h : e ∈ y) : f e ∈ x := by
  rw [← s.yx]
  exact mem_map_of_mem h

theorem fixed (s : Switch u x y f) (sq : F.Face u x) {e} (h : e ∈ x) (k : e ∈ y) :
    f e = e := injective_on (sq.distinct) (s.backward k) h (s.lab e)

theorem labels (s : Switch u x y f) (r : Row) : (r.map f).map u = r.map u := by
  rw [map_map]
  exact map_inj_left.mpr (fun e _ => s.lab e)

theorem restrict (s : Switch u x y f) {l r : Row} (p : (x ++ l).Perm (y ++ r))
    (nd : (x ++ l).Nodup) : l.Perm (r.map f) := by
  have closed (e) (h : e ∈ x ++ l) : f e ∈ x ++ l := by
    by_cases hx : e ∈ x
    · exact p.symm.subset (mem_append_left _ (s.forward hx))
    by_cases hy : e ∈ y
    · exact mem_append_left _ (s.backward hy)
    rwa [s.out e hx hy]
  have nd' : ((x ++ l).map f).Nodup := Pairwise.map f
      (fun a b h eq => h (by rw [← s.inv a,eq,s.inv])) nd
  have q : (x ++ l).Perm ((x ++ l).map f) := by
    apply (perm_ext_iff_of_nodup nd nd').mpr
    intro e
    exact ⟨fun h => mem_map.mpr ⟨f e,closed e h,s.inv e⟩,fun h => by
      obtain ⟨a,ha,rfl⟩ := mem_map.mp h
      exact closed _ ha⟩
  have k := q.trans (p.map f)
  rw [map_append, s.yx] at k
  exact (perm_append_left_iff _).mp k
end Switch


theorem sync {x : Row} {X V W : Paint} (sq : F.Face u x) (p : Integral X V x)
    (q : Integral X W x) {e} (he : e ∈ x) (agree : V e = W e) :
    ∀ z ∈ x, V z = W z := by
  have le := sq.len
  obtain _|⟨a,_|⟨b,_|⟨c,l⟩⟩⟩ := x <;>
    simp at le
  all_goals
    simp only [Integral,roll,cons_append,map_cons,cons.injEq] at p q
    simp only [mem_cons] at he ⊢
    grind

/-- A coloring on the reconnected map extends to both deleted rows.
    The common edge a supplies the missing parity bit. -/
theorem Switch.lift {x y : Row} {f : D → D} (s : Switch u x y f) (sq : F.Face u x)
    (nd : x.Nodup) {a} (hx : a ∈ x) (hy : a ∈ y) (X : Paint) :
    ∃ Y : Paint, par Y x = false ∧ par Y y = false ∧ (∀ e, Y (f e) = Y e) ∧
      (∀ e, e ∉ x → Y e = X e) ∧ (∀ e, e ∉ y → Y e = X (f e)) := by
  let U : Paint := fun e => if e ∈ x then X (f e) else X e
  have sym (e) : U (f e) = U e := by
    by_cases p : e ∈ x
    · by_cases r : f e ∈ x
      · have k := s.fixed sq r (s.forward p)
        have z : f e = e := k.symm.trans (s.inv e)
        rw [z]
      · simp [U,p,r]
    by_cases q : e ∈ y
    · simp [U,p,s.backward q,s.inv]
    rw [s.out _ p q]
  let Z : Paint := fun z => if z = a then par U x else false
  let Y : Paint := fun z => U z ^^ Z z
  have fix := s.fixed sq hx hy
  have symY (e) : Y (f e) = Y e := by
    have test : f e = a ↔ e = a :=
      ⟨fun h => by rw [← s.inv e,h,fix],fun h => by rw [h,fix]⟩
    simp only [Y,Z,sym,test]
  have px : par Y x = false := by
    unfold Y
    rw [par_xor,show par Z x = par U x from par_point a _ nd hx,Bool.xor_self]
  refine ⟨Y,px,?_,symY,?_,?_⟩
  · rw [← s.xy,par_map,show Y ∘ f = Y from funext symY,px]
  · intro e h
    have ne : e ≠ a := fun eq => h (eq.symm ▸ hx)
    simp [Y,Z,U,h,ne]
  · intro e h
    have ne : e ≠ a := fun eq => h (eq.symm ▸ hy)
    by_cases p : e ∈ x
    · simp [Y,Z,U,ne,p]
    simp [Y,Z,U,ne,p,s.out _ p h]


theorem Switch.cancel {P Q : Rows} {x y : Row} {f : D → D}
    (s : Switch u x y f) (sq : F.Face u x) (nx : (x::P : Rows).flatten.Nodup)
    (ny : (y::Q : Rows).flatten.Nodup) (plan : Exact (x::P) (y::Q))
    {a} (hx : a ∈ x) (hy : a ∈ y) : Exact P (Q.map (map f)) := by
  obtain ⟨nd,_,dx⟩ := nodup_cons_parts nx
  obtain ⟨_,_,dy⟩ := nodup_cons_parts ny
  intro X xp xq
  obtain ⟨Y,px,py,sym,ey,ef⟩ := s.lift sq nd hx hy X
  have left (r) (h : r ∈ P) (e) (he : e ∈ r) : Y e = X e :=
    ey e (fun h' => dx e h' (row_sub h he))
  have right (r) (h : r ∈ Q) (e) (he : e ∈ r) : Y e = X (f e) :=
    ef e (fun h' => dy e h' (row_sub h he))
  have l (r) (h : r ∈ P) : par Y r = false := (par_agree (left r h)).trans (xp r h)
  have k (r) (h : r ∈ Q) : par Y r = false := by
    rw [par_agree (Y := X ∘ f) (right r h), ← par_map]
    exact xq _ (mem_map_of_mem h)
  obtain ⟨V,ip,iq⟩ := plan Y (forall_mem_cons.mpr ⟨px,l⟩) (forall_mem_cons.mpr ⟨py,k⟩)
  rw [forall_mem_cons] at ip iq
  have mat : Integral Y (V ∘ f) x := by
    have h : Integral Y V (x.map f) := s.xy.symm ▸ iq.1
    have m := h.pull
    rwa [show Y ∘ f = Y from funext sym] at m
  have agree := sync sq mat ip.1 hx (congrArg V (s.fixed sq hx hy))
  have vf (e) : V (f e) = V e := by
    by_cases u : e ∈ x
    · exact agree e u
    by_cases v : e ∈ y
    · exact (congrArg V (s.inv e)).symm.trans (agree _ (s.backward v)) |>.symm
    rw [s.out _ u v]
  refine ⟨V,fun r hr => (ip.2 r hr).agree (left r hr),?_⟩
  intro r hr
  obtain ⟨r,hm,rfl⟩ := mem_map.mp hr
  exact (iq.2 r hm).push (right r hm) vf

theorem cancel_pair {x y : Row} (hf : F.Separated) (M : F.MapPair u (x::P) (y::Q) n)
    {a} (hx : a ∈ x) (hy : a ∈ y) (eq : F.label (x.map u) = F.label (y.map u)) :
    ∃ R, F.MapPair u P R n ∧ (∀ c, weight u c R = weight u c Q) := by
  have nd := M.pair.nodup_iff.mp M.distinct
  have sq := M.pos x (by simp)
  have eq' := sq.same hf (M.neg y (by simp)) hx hy eq
  obtain ⟨f,s⟩ := switch_exists eq' sq (nodup_cons_parts M.distinct).1
    (nodup_cons_parts nd).1
  refine ⟨Q.map (map f), ⟨(forall_mem_cons.mp M.pos).2, ?_,?_,
    (nodup_cons_parts M.distinct).2.1,s.cancel sq M.distinct nd M.plan hx hy,?_⟩,?_⟩
  · intro r h
    obtain ⟨r,hr,rfl⟩ := mem_map.mp h
    unfold Face
    rw [s.labels]
    exact M.neg r (by simp [hr])
  · have h := s.restrict (l := P.flatten) (r := Q.flatten) M.pair M.distinct
    rwa [map_flatten] at h
  · have h := M.value
    change entry d (F.label (x.map u)) Col.x + F.bill u P - (entry d (F.label (y.map u)) Col.x + F.bill u Q) = n at h
    have m : F.bill u (Q.map (map f)) = F.bill u Q := by
      simp only [bill,map_map,Function.comp_def,s.labels]
    rw [eq'] at h
    rw [m]; omega

  · intro c
    simp only [weight,map_map,Function.comp_def,s.labels]

end Crown.Frame
