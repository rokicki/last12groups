import Five.Splice

/-! Parent-before-child cancellation. No constraint is imposed on the
other sides of two matching triangles. -/
namespace Crown.Frame
open List Col
open Class12 (D Row Rows Paint par par_perm Integral Exact roll roll_perm
  Motion Rotates Rotations on_set injective_on map_extends nodup_cons_parts
  row_sub allperm par_point par_map par_xor par_agree)
variable {d : Job} {F : Frame d} {u : F.Names} {P Q : Rows} {r s : Row} {n : Int}

variable {A B : Rows} {x y : Row} {f : D → D}

structure Duo where
  top : Row
  bot : Row

namespace Duo
variable {p q t : Duo} {L : List Duo}

def sig (u : F.Names) (p : Duo) := p.top.map u
def fits (u : F.Names) (P Q : Rows) (p : Duo) : Prop :=
  p.top ∈ P ∧ p.bot ∈ Q ∧ sig u p = p.bot.map u

def ready (p : Duo) : Prop := ∃ i ∈ p.top, i ∈ p.bot
def cross (u : F.Names) (p q : Duo) : Prop :=
  ∃ i ∈ p.top, i ∈ q.bot ∧ ∃ j ∈ p.bot, j ∈ q.top ∧ u i = u j

def sew (f : D → D) (p : Duo) := Duo.mk p.top (p.bot.map f)

theorem sew_sig (f : D → D) (u : F.Names) (L : List Duo) :
    (L.map (sew f)).map (sig u) = L.map (sig u) := by rw [map_map]; rfl

/-- K records which pairs can already be reached. -/
def Linked (u : F.Names) (K : Duo → Prop) : List Duo → Prop
  | [] => True
  | p::L => K p ∧ Linked u (fun q => K q ∨ cross u q p) L

theorem Linked.transform {K H : Duo → Prop} {g : Duo → Duo} (h : Linked u K L)
    (a : ∀ p ∈ L, K p → H (g p))
    (b : ∀ p ∈ L, ∀ q ∈ L, cross u p q → cross u (g p) (g q)) :
    Linked u H (L.map g) := by
  induction L generalizing K H with
  | nil => trivial
  | cons p L ih =>
    rw [Linked] at h
    rw [map_cons,Linked]
    refine ⟨a p mem_cons_self h.1,ih h.2 ?_ ?_⟩
    · intro q hq
      exact Or.imp (a q (mem_cons_of_mem _ hq)) (b q (mem_cons_of_mem _ hq) p mem_cons_self)
    · exact fun q hq t ht => b q (mem_cons_of_mem _ hq) t (mem_cons_of_mem _ ht)

structure Agrees (u : F.Names) (P Q : Rows) (L : List Duo) : Prop where
  good : ∀ p ∈ L, fits u P Q p
  fresh : (L.map (sig u)).Nodup

theorem Agrees.reorder (a : Agrees u P Q L) (l : P.Perm A) (r : Q.Perm B) :
    Agrees u A B L :=
  ⟨fun p h => ⟨l.subset (a.good p h).1,r.subset (a.good p h).2.1,(a.good p h).2.2⟩,a.fresh⟩

theorem sew_list (a : Agrees u (p.top::P) (p.bot::Q) (p::L))
    (k : Linked u (fun q => ready q ∨ cross u q p) L)
    (sq : F.Face u p.top) (s : Switch u p.top p.bot f)
    (nd : (p.top::P : Rows).flatten.Nodup) (nd' : (p.bot::Q : Rows).flatten.Nodup) :
    Agrees u P (Q.map (map f)) (L.map (sew f)) ∧ Linked u ready (L.map (sew f)) := by
  have fresh := a.fresh
  rw [map_cons,nodup_cons] at fresh
  have live (q) (h : q ∈ L) : fits u P Q q := by
    obtain ⟨l,r,c⟩ := a.good q (mem_cons_of_mem p h)
    have ne : sig u p ≠ sig u q := fun eq => fresh.1 (eq.symm ▸ mem_map_of_mem h)
    refine ⟨(mem_cons.mp l).resolve_left (fun eq => ne (congrArg (map u) eq.symm)),
      (mem_cons.mp r).resolve_left (fun eq => ne ?_),c⟩
    rw [c,eq]
    exact (a.good _ mem_cons_self).2.2
  have same (q) (hq : q ∈ L) (t) (ht : t ∈ L) (i) (hi : i ∈ q.top) (ki : i ∈ t.bot) :
      i ∈ (sew f t).bot := by
    have u1 : i ∉ p.top := fun y => (nodup_cons_parts nd).2.2 i y (row_sub (live q hq).1 hi)
    have u2 : i ∉ p.bot := fun y => (nodup_cons_parts nd').2.2 i y (row_sub (live t ht).2.1 ki)
    exact mem_map.mpr ⟨i,ki,s.out i u1 u2⟩
  refine ⟨⟨?_,by rw [sew_sig];exact fresh.2⟩,Linked.transform k ?_ ?_⟩
  · intro q hq
    obtain ⟨q,kq,rfl⟩ := mem_map.mp hq
    obtain ⟨l,r,c⟩ := live q kq
    exact ⟨l,mem_map_of_mem r,c.trans (s.labels _).symm⟩
  · intro q hq h
    rcases h with ⟨i,hi,ki⟩|⟨i,hi,ki,j,hj,kj,eq⟩
    · exact ⟨i,hi,same q hq q hq i hi ki⟩
    · have e : f i = j :=
        injective_on sq.distinct (s.backward ki) kj ((s.lab i).trans eq)
      exact ⟨i,hi,mem_map.mpr ⟨j,hj,by rw [← e,s.inv]⟩⟩
  · rintro q hq t ht ⟨i,hi,ki,j,hj,kj,eq⟩
    exact ⟨i,hi,same q hq t ht i hi ki,j,same t ht q hq j kj hj,kj,eq⟩

end Duo
end Crown.Frame
