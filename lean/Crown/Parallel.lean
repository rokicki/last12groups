import Crown.Cut

/-! A minimal diagram has no pair of parallel edges. -/
namespace Crown.Frame
open List Col
open Class12 (D Row Rows Paint par par_perm Integral Exact roll roll_perm
  Motion Rotates Rotations on_set injective_on map_extends nodup_cons_parts
  row_sub allperm par_point par_map par_xor par_agree)
variable {d : Job} {F : Frame d} {u : F.Names} {P Q : Rows} {r s : Row} {n : Int}

variable {A B C E : Rows} {a b : D}

theorem Side.closed (h : Side A C a b) (eq : u a = u b)
    (M : F.MapPair u (A++B) (C++E) n) (v : Locked (A++B) (C++E) a b) :
    F.MapPair u A (C.map (map (joinSide a b))) (F.bill u A - F.bill u C) := by
  have m := M.distinct
  have k := M.pair.nodup_iff.mp M.distinct
  rw [flatten_append,nodup_append] at m k
  refine ⟨fun r hr => M.pos r (mem_append_left _ hr),?_,h.matched m.1 k.1,m.1,
    h.plan eq M v,?_⟩
  · intro r hr
    obtain ⟨t,ht,rfl⟩ := mem_map.mp hr
    unfold Face
    rw [joinLabels eq]
    exact M.neg t (mem_append_left _ ht)
  · simp only [bill,map_map,Function.comp_def,joinLabels eq]

theorem Side.zero (h : Side A C a b) (eq : u a = u b)
    (M : Minimal u (A++B) (C++E) n) (v : Locked (A++B) (C++E) a b)
    (ne : B ≠ []) : F.bill u A - F.bill u C = 0 := by
  apply Classical.byContradiction
  intro nz
  have l := M.small (h.closed eq M.toMapPair v) nz
  have w (c : Ink -> Nat) :
      weight u c (C.map (map (joinSide a b))) = weight u c C := by
    simp only [weight,map_map,Function.comp_def,joinLabels eq]
  have add (c : Ink -> Nat) (X Y : Rows) :
      weight u c (X++Y) = weight u c X + weight u c Y := by
    simp [weight]
  simp only [leCost,price,weight2,add,w] at l
  apply ne
  apply (price_has (u:=u) (P:=B) (Q:=E) ?_ ?_).1 <;> simp only [price,weight2] <;> omega

theorem Locked.flip (h : Locked P Q a b) : Locked P Q b a :=
  fun X V p q => (h X V p q).symm

theorem Locked.reorder {A C : Rows} (v : Locked P Q a b) (p : P.Perm A) (q : Q.Perm C) :
    Locked A C a b :=
  fun X V h k => v X V ((allperm p).mpr h) ((allperm q).mpr k)

theorem Side.both (h : Side A C a b) (eq : u a = u b)
    (M : Minimal u (A++B) (C++E) n) (v : Locked (A++B) (C++E) a b)
    (e : a ∈ (A++B).flatten) (f : b ∈ (A++B).flatten) : False := by
  have ma := M.distinct
  have mc := M.pair.nodup_iff.mp ma
  rw [flatten_append,nodup_append] at ma mc
  have ma' := M.pair.mem_iff.mp e
  have all := M.pair
  rw [flatten_append,flatten_append] at all
  rw [flatten_append,mem_append] at ma' f
  have i := ma'.resolve_left h.noL
  have j := f.resolve_left h.noR
  have opp : Side B E b a := by
    refine ⟨j,fun he => mc.2.2 b h.neg _ he rfl,i,fun hb => ma.2.2 a h.pos _ hb rfl,?_⟩
    intro t u0 v0
    have z := h.other t v0 u0
    have m := all.mem_iff (a:=t)
    rw [mem_append,mem_append] at m
    constructor
    · intro x
      exact (m.mp (Or.inr x)).resolve_left (fun y => ma.2.2 _ (z.mpr y) _ x rfl)
    · intro x
      exact (m.mpr (Or.inr x)).resolve_left (fun y => mc.2.2 _ (z.mp y) _ x rfl)
  have x := h.zero eq M v (by intro l; rw [l] at j; contradiction)
  have y := opp.zero eq.symm (M.reorder perm_append_comm perm_append_comm)
    (v.flip.reorder perm_append_comm perm_append_comm) (by
      have k := h.pos
      intro l;rw [l] at k;contradiction)
  have z0 := M.value
  have add (X Y : Rows) : F.bill u (X++Y) = F.bill u X + F.bill u Y := by simp [bill]
  rw [add,add] at z0
  exact M.nonzero (by omega)

theorem Minimal.unique (M : Minimal u P Q n)
    (e : a ∈ P.flatten) (f : b ∈ P.flatten) (eq : u a = u b)
    (v : Locked P Q a b) (dep : ∀ X, Flat P X -> Flat Q X -> X a = X b) : a=b := by
  apply Classical.byContradiction
  intro ne
  obtain ⟨A,B,C,E,p,q,h⟩ := split_bias dep
  have W := M.reorder p q
  have t := v.reorder p q
  have k := W.distinct
  have l := W.pair.nodup_iff.mp k
  rw [flatten_append,nodup_append] at k l
  have r := h.sides k.1 l.1 ne (fun r hr => W.pos r (mem_append_left _ hr))
    (fun r hr => W.neg r (mem_append_left _ hr))
  have g := p.flatten.subset e
  have j := p.flatten.subset f
  rcases r with r|r
  · exact r.both eq W t g j
  · exact r.both eq.symm W t.flip j g
end Crown.Frame
