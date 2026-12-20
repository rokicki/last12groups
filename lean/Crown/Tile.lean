import Crown.Site
/-! A triangle may begin at any of its corners. -/
namespace Crown.Frame
open List Col
open Class12 (D Row Rows Paint par par_perm Integral Exact roll roll_perm
  Motion Rotates Rotations on_set injective_on map_extends nodup_cons_parts
  row_sub allperm par_point par_map par_xor par_agree)
variable {d : Job} {F : Frame d} {u : F.Names} {P Q : Rows} {r s : Row} {n : Int}

structure Tile where
  a : Ray
  b : Ray
  c : Ray
  ink : Ink
  deriving DecidableEq, Repr

namespace Tile
variable {S : Site F} {a b c : Ray} {s₀ : Ink} {t : Tile} {A B : List Tile}

def loop (t : Tile) : Loop := [t.a,t.b,t.c]
def pos (t : Tile) := t.a.2
def cycle (t : Tile) := mk t.b t.c t.a t.ink
def costOf (f : Bool -> Ink -> Int) (t : Tile) := f t.pos t.ink

structure Good (S : Site F) (t : Tile) : Prop where
  ab : t.a.2 = t.b.2
  bc : t.b.2 = t.c.2
  edge1 : S.Join t.a t.b (load d t.b.2 (S.col t.b) t.ink)
  edge2 : S.Join t.b t.c (load d t.c.2 (S.col t.c) t.ink)
  edge3 : S.Join t.c t.a (load d t.a.2 (S.col t.a) t.ink)

theorem Good.turn (h : Good S t) : Good S t.cycle :=
  ⟨h.bc,(h.ab.trans h.bc).symm,h.edge2,h.edge3,h.edge1⟩

theorem Good.one (h : Good S t) : S.col t.b = nextCol t.pos (S.col t.a) :=
  h.edge1.color.symm.trans (S.col_rev _)

theorem Good.two (h : Good S t) : S.col t.c = nextCol (!t.pos) (S.col t.a) := by
  rw [<-h.edge2.color,S.col_rev,<-h.ab,h.one]
  exact next_next _ _

theorem Good.close (h : Good S t) : Loop.Closed S.tag t.loop :=
  Loop.start.mpr ⟨h.edge1.tag,h.edge2.tag,h.edge3.tag⟩

theorem Good.step (h : Good S t) :
    F.go (S.mid t.a) (S.col t.b) (load d t.pos (S.col t.b) t.ink) = S.mid t.b := by
  rw [pos,h.ab]
  exact h.edge1.frame

@[simp] theorem cycle3 (t : Tile) : t.cycle.cycle.cycle = t := rfl
theorem loop_cycle (t : Tile) : t.cycle.loop = roll t.loop := rfl
theorem cycle_perm (t : Tile) : t.cycle.loop.Perm t.loop := roll_perm t.loop

def Turns (s t : Tile) := s=t ∨ s=t.cycle ∨ s=t.cycle.cycle

theorem Turns.turn {s t : Tile} (h : Turns s t) : Turns s.cycle t := by
  rcases h with rfl|rfl|rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)
  · exact Or.inl rfl

theorem Turns.good {s t : Tile} (h : Turns s t) (k : Good S t) : Good S s := by
  rcases h with rfl|rfl|rfl
  · exact k
  · exact k.turn
  · exact k.turn.turn

theorem Turns.perm {s t : Tile} (h : Turns s t) : s.loop.Perm t.loop := by
  rcases h with rfl|rfl|rfl
  · exact Perm.refl _
  · exact cycle_perm _
  · exact (cycle_perm _).trans (cycle_perm _)

theorem Turns.worth {s t : Tile} (h : Turns s t) (k : Good S t) (f : Bool -> Ink -> Int) :
    costOf f s = costOf f t := by
  rcases h with rfl|rfl|rfl
  · rfl
  · exact congrArg (fun p => f p _) k.ab.symm
  · exact congrArg (fun p => f p _) (k.ab.trans k.bc).symm

theorem rotate_complete {K : Loops}
    (h : Loop.Complete (t.loop::K)) : Loop.Complete (t.cycle.loop::K) :=
  Loop.Complete.turn (L:=[t.a]) (M:=[t.b,t.c]) h

theorem Turns.complete {s t : Tile} {K : Loops} (h : Turns s t)
    (k : Loop.Complete (t.loop::K)) : Loop.Complete (s.loop::K) := by
  rcases h with rfl|rfl|rfl
  · exact k
  · exact rotate_complete k
  · exact rotate_complete (rotate_complete k)

end Tile
namespace Net
variable {T : Net F} {a b : Ray}

def cell (T : Net F) (a : Ray) := Tile.mk a (T.side (T.side a)) (T.side a) (T.ink a)

theorem cell_turn (h : T.ok a) : T.cell (T.side a) = (T.cell a).cycle.cycle := by
  simp only [cell,Tile.cycle,third h,side_ink h]

theorem cell_good (h : T.ok a) : Tile.Good T.site (T.cell a) := by
  refine ⟨by simp [cell],by simp [cell],?_,?_,nextJoin h⟩
  · have d := nextJoin h.side.side
    rw [third h,side_ink h.side,side_ink h] at d
    exact d
  · have d := nextJoin h.side
    rw [side_ink h] at d
    exact d

end Net
end Crown.Frame
