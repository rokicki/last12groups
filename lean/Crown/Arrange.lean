import Crown.Normalize

/-! Returning a collection of triangles to the two canonical row lists. -/
namespace Crown.Frame
open List Col
open Class12 (D Row Rows Paint par par_perm Integral Exact roll roll_perm
  Motion Rotates Rotations on_set injective_on map_extends nodup_cons_parts
  row_sub allperm par_point par_map par_xor par_agree)
variable {d : Job} {F : Frame d} {u : F.Names} {P Q : Rows} {r s : Row} {n : Int}

namespace Tile
variable {S : Site F} {a b c : Ray} {s₀ : Ink} {t : Tile} {A B : List Tile}

open Loop

def loops (A : List Tile) := A.map loop
def ledger (A : List Tile) (f : Bool -> Ink -> Int) := (A.map (costOf f)).sum
def Valid (S : Site F) (A : List Tile) := ∀ t ∈ A, Good S t

@[simp] theorem loops_cons : loops (t::A) = t.loop :: loops A := rfl
@[simp] theorem loops_append : loops (A++B) = loops A ++ loops B := map_append
@[simp] theorem ledger_cons (f : Bool -> Ink -> Int) :
    ledger (t::A) f = costOf f t + ledger A f := sum_cons
@[simp] theorem ledger_append (f : Bool -> Ink -> Int) :
    ledger (A++B) f = ledger A f + ledger B f := by simp [ledger]
theorem ledger_perm (p : A.Perm B) (f : Bool -> Ink -> Int) : ledger A f = ledger B f :=
  sum_eq (p.map _)

theorem face_insert (p : Bool) (P Q : Rows) (r : Row) :
    (order p r :: faces P Q).Perm (faces (if p then r::P else P) (if p then Q else r::Q)) := by
  cases p
  · exact perm_middle.symm
  · exact Perm.refl _

theorem account_insert {g : F.G} {s : Ink} (hf : F.Separated) (p : Bool)
    (P Q : Rows) (h : r.map u = F.face g s) (f : Bool -> Ink -> Int) :
    account u (if p then r::P else P) (if p then Q else r::Q) f =
      f p s + account u P Q f := by
  cases p <;> simp [account,charge,h,label_face hf] <;> omega

structure Arranged (S : Site F) (A : List Tile) (P Q : Rows) : Prop where
  positive : ∀ r ∈ P, F.Face S.u r
  negative : ∀ r ∈ Q, F.Face S.u r
  exacts : ∀ K, Complete (K ++ loops A) -> Complete (K ++ faces P Q)
  perm : (loops A).flatten.Perm (faces P Q).flatten
  prices : ∀ f, ledger A f = account S.u P Q f
  tags : ∀ l ∈ faces P Q, Closed S.tag l

theorem insert {h : Tile} (hf : F.Separated) (ar : Arranged S A P Q)
    (v : Good S t) (g : Turns h t) (k : S.col h.a = x) :
    Arranged S (t::A) (if h.pos then h.standard::P else P)
      (if h.pos then Q else h.standard::Q) := by
  have i := g.good v
  obtain ⟨m,z⟩ := i.form k
  have l : F.Face S.u h.standard := ⟨_,_,z⟩
  have r := face_insert h.pos P Q h.standard
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · split
    · exact forall_mem_cons.mpr ⟨l,ar.positive⟩
    · exact ar.positive
  · split
    · exact ar.negative
    · exact forall_mem_cons.mpr ⟨l,ar.negative⟩
  · intro K c
    rw [loops_cons] at c
    have w : Complete (h.loop::(K++loops A)) := g.complete (c.reorder perm_middle)
    have b : Complete ((h.loop::K)++faces P Q) := ar.exacts _ w
    rw [i.format,cons_append] at b
    exact b.reorder (perm_middle.symm.trans ((Perm.refl _).append r))
  · refine Perm.trans ?_ r.flatten
    rw [loops_cons,flatten_cons,flatten_cons,<-i.format]
    exact g.perm.symm.append ar.perm
  · intro f
    rw [ledger_cons,ar.prices,account_insert hf _ _ _ z,<-g.worth v f]
    rfl
  · intro l hl
    rcases mem_cons.mp (r.symm.subset hl) with m|m
    · rw [m,<-i.format];exact i.close
    · exact ar.tags _ m

theorem arrange (hf : F.Separated) (v : Valid S A) : ∃ P Q, Arranged S A P Q := by
  induction A with
  | nil => exact ⟨[],[],by simp,by simp,fun _ e => e,.nil,fun _ => rfl,by simp [faces]⟩
  | cons t A ih =>
    rw [Valid,forall_mem_cons] at v
    obtain ⟨P,Q,g⟩ := ih v.2
    obtain ⟨h,t,k⟩ := v.1.to_x
    exact ⟨_,_,insert hf g v.1 t k⟩

theorem Arranged.complete (g : Arranged S A P Q) (k : Complete (loops A)) :
    Complete (faces P Q) := g.exacts [] k

theorem Arranged.pair (g : Arranged S A P Q) (k : Complete (loops A)) :
    F.MapPair S.u P Q (F.bill S.u P - F.bill S.u Q) := by
  have m := g.complete k
  obtain ⟨a,b⟩ := pair_order m.solid
  exact ⟨g.positive,g.negative,a,b,(ordered_plan (fun r h => (g.positive r h).len)
    (fun r h => (g.negative r h).len)).mp m.plan,rfl⟩

end Tile
end Crown.Frame
