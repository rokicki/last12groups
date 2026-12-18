import Class12.Basic

/-!
Remove a positive and a negative copy of the same square joined along
an edge. The remaining negative rows are reindexed through an involution.
A shared edge lets us extend a coloring and synchronize its potentials.
-/
namespace Class12
open List

theorem injective_on {α β} {l : List α} {f : α → β} (nd : (l.map f).Nodup)
    {a b : α} (ha : a ∈ l) (hb : b ∈ l) (eq : f a = f b) : a = b := by
  induction l with
  | nil => simp at ha
  | cons x l ih =>
    rw [map_cons,nodup_cons] at nd
    rcases mem_cons.mp ha with rfl|hu <;> rcases mem_cons.mp hb with rfl|hv
    · rfl
    · exact (nd.1 (eq.symm ▸ mem_map_of_mem hv)).elim
    · exact (nd.1 (eq ▸ mem_map_of_mem hu)).elim
    · exact ih nd.2 hu hv

theorem square_labels {r} (h : Square r) : (r.map Prod.fst).Nodup := by
  obtain ⟨t,e⟩ := h
  rw [e]
  exact (by decide : ∀ t : L, (rel t).Nodup) t

structure Switch (x y : Row) (f : D → D) : Prop where
  lab : ∀ e, (f e).1 = e.1
  inv : ∀ e, f (f e) = e
  xy : x.map f = y
  yx : y.map f = x
  out : ∀ e, e ∉ x → e ∉ y → f e = e

theorem switch_exists {x y : Row} (eq : x.map Prod.fst = y.map Prod.fst)
    (sq : Square x) (nx : x.Nodup) (ny : y.Nodup) : ∃ f, Switch x y f := by
  have ux := square_labels sq
  have uy : (y.map Prod.fst).Nodup := eq ▸ ux
  have len : x.length = y.length := by simpa using congrArg length eq
  obtain ⟨g,hg⟩ := map_extends x y nx len
  obtain ⟨k,hk⟩ := map_extends y x ny len.symm
  have gmap (e) (h : e ∈ x) : g e ∈ y := hg ▸ mem_map_of_mem h
  have kmap (e) (h : e ∈ y) : k e ∈ x := hk ▸ mem_map_of_mem h
  have glab : ∀ e ∈ x, (g e).1 = e.1 := by
    have he : x.map (Prod.fst ∘ g) = x.map Prod.fst := by rw [← map_map, hg, eq]
    exact map_inj_left.mp he
  have klab : ∀ e ∈ y, (k e).1 = e.1 := by
    have he : y.map (Prod.fst ∘ k) = y.map Prod.fst := by rw [← map_map, hk, eq]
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

theorem forward (s : Switch x y f) {e} (h : e ∈ x) : f e ∈ y := by
  rw [← s.xy]
  exact mem_map_of_mem h

theorem backward (s : Switch x y f) {e} (h : e ∈ y) : f e ∈ x := by
  rw [← s.yx]
  exact mem_map_of_mem h

theorem fixed (s : Switch x y f) (sq : Square x) {e} (h : e ∈ x) (k : e ∈ y) :
    f e = e := injective_on (square_labels sq) (s.backward k) h (s.lab e)

theorem labels (s : Switch x y f) (r : Row) : (r.map f).map Prod.fst = r.map Prod.fst := by
  rw [map_map]
  exact map_inj_left.mpr (fun e _ => s.lab e)

theorem restrict (s : Switch x y f) {l r : Row} (p : (x ++ l).Perm (y ++ r))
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


theorem par_map (X : Paint) (f : D → D) (r : Row) :
    par X (r.map f) = par (X ∘ f) r := by
  induction r <;> simp [par, *]

theorem par_zero {Y : Paint} {l : Row} (h : ∀ e ∈ l, Y e = false) :
    par Y l = false := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [forall_mem_cons] at h
    rw [par, h.1, ih h.2, Bool.false_xor]

theorem par_point (a : D) (b : Bool) {l : Row} (nd : l.Nodup) (h : a ∈ l) :
    par (fun z => if z = a then b else false) l = b := by
  induction l with
  | nil => simp at h
  | cons z l ih =>
    rw [nodup_cons] at nd
    rw [par]
    rcases mem_cons.mp h with rfl|hm
    · rw [ite_eq_left rfl,par_zero, Bool.xor_false]
      intro c hc
      exact ite_eq_right (fun (e : c = a) => nd.1 (e ▸ hc))
    · rw [ite_eq_right (fun (e : z = a) => nd.1 (e.symm ▸ hm)),
        ih nd.2 hm, Bool.false_xor]

theorem Integral.agree {Y X V : Paint} {l : Row} (h : Integral Y V l)
    (eq : ∀ e ∈ l, Y e = X e) : Integral X V l := by
  unfold Integral at *
  exact h.trans (map_inj_left.mpr fun e he => by rw [eq e he])

theorem Integral.pull {Y V : Paint} {l : Row} {f : D → D} (h : Integral Y V (l.map f)) :
    Integral (Y ∘ f) (V ∘ f) l := by
  simpa only [Integral,roll_map,map_map,Function.comp_def] using h

theorem Integral.push {Y X V : Paint} {l : Row} {f : D → D} (h : Integral Y V l)
    (eq : ∀ e ∈ l, Y e = X (f e)) (eqV : ∀ e, V (f e) = V e) :
    Integral X V (l.map f) := by
  have e : V ∘ f = V := funext eqV
  unfold Integral
  rw [roll_map, map_map, e,map_map]
  exact h.trans (map_inj_left.mpr fun z hz => by simp only [Function.comp_apply,eqV,eq z hz])

theorem sync {x : Row} {X V W : Paint} (sq : Square x) (p : Integral X V x)
    (q : Integral X W x) {e} (he : e ∈ x) (agree : V e = W e) :
    ∀ z ∈ x, V z = W z := by
  obtain ⟨a,b,c,d,rfl,_⟩ := square_form sq
  simp only [Integral,roll,cons_append,nil_append,map_cons,map_nil,
    cons.injEq,and_true] at p q
  simp only [mem_cons, not_mem_nil, or_false] at he ⊢
  grind

/-- A coloring on the reconnected map extends to both deleted squares.
    The common edge a supplies the missing parity bit. -/
theorem Switch.lift {x y : Row} {f : D → D} (s : Switch x y f) (sq : Square x)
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


theorem Exact.reorder {P Q P' Q' : Rows} (ex : Exact P Q)
    (p : P.Perm P') (q : Q.Perm Q') : Exact P' Q' := by
  intro X h g
  obtain ⟨V,hp,hq⟩ := ex X ((allperm p).mpr h) ((allperm q).mpr g)
  exact ⟨V,(allperm p).mp hp,(allperm q).mp hq⟩

theorem Diagram.reorder {P Q P' Q' : Rows} {W B} (d : Diagram W P Q B)
    (p : P.Perm P') (q : Q.Perm Q') : Diagram W P' Q' B :=
  ⟨(allperm p).mp d.pos,(allperm q).mp d.neg,d.rim,
    p.flatten.symm.trans (d.pair.trans (q.flatten.append_left B)),
    p.flatten.nodup_iff.mp d.distinct,d.planar.reorder p (q.cons B)⟩

theorem Switch.cancel {P Q : Rows} {x y : Row} {f : D → D}
    (s : Switch x y f) (sq : Square x) (nx : (x::P : Rows).flatten.Nodup)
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

theorem cancel_pair {x y P Q B W} (d : Diagram W (x::P) (y::Q) B)
    {a} (hx : a ∈ x) (hy : a ∈ y) (eq : x.map Prod.fst = y.map Prod.fst) :
    ∃ R C, Diagram W P R C := by
  have swap := Perm.swap y B Q
  have perm := d.pair.trans swap.flatten
  have nd := perm.nodup_iff.mp d.distinct
  have sq := d.pos x (by simp)
  obtain ⟨f,s⟩ := switch_exists eq sq (nodup_cons_parts d.distinct).1
    (nodup_cons_parts nd).1
  refine ⟨Q.map (map f), B.map f, (forall_mem_cons.mp d.pos).2, ?_,
    (s.labels _).trans d.rim,?_,(nodup_cons_parts d.distinct).2.1,?_⟩
  · intro r h
    obtain ⟨r,hr,rfl⟩ := mem_map.mp h
    unfold Square
    rw [s.labels]
    exact d.neg r (by simp [hr])
  · have h := s.restrict (l := P.flatten) (r := (B::Q : Rows).flatten) perm d.distinct
    rwa [map_flatten,map_cons,flatten_cons] at h
  · exact s.cancel sq d.distinct nd (d.planar.reorder (.refl _) swap) hx hy

theorem reduce {P Q B W} (d : Diagram W P Q B) :
    ∃ R S C, Diagram W R S C ∧ NoFold R S := by
  by_cases done : NoFold P Q
  · exact ⟨_,_,_,d,done⟩
  unfold NoFold at done
  simp at done
  obtain ⟨x,hp,y,hq,i,j,hx,hy,eq⟩ := done
  obtain ⟨l,r,rfl⟩ := mem_iff_append.mp hp
  obtain ⟨s,t,rfl⟩ := mem_iff_append.mp hq
  obtain ⟨R,C,smaller⟩ := cancel_pair (d.reorder perm_middle perm_middle) hx hy eq
  exact reduce smaller
termination_by P.length
decreasing_by subst_vars; simp

end Class12
