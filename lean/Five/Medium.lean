import Five.Batches

/-! Graphs for a single high center. A state number need only
agree at adjacent spokes. Collisions allow extra walks. -/
namespace Crown.Frame.Sight
open List Col
variable {α : Type} {u v : Nat} {c : Col} {s t : Tone}

open Class12 (roll)


structure Glyph where
  h : Bool
  tone : Tone
  near : Star
  deriving DecidableEq, Repr, Hashable, Inhabited

structure Line where
  src : Nat
  dst : Nat
  pos : Nat
  code : Int
  glyph : Glyph
  deriving DecidableEq, Repr, Inhabited

def wings (w : Star) := (tags w).map (Wing.mk w)

def middleNode (t : Nat) (a b : Wing) :=
  16*((hash (a,b)).toNat % 2^50) + t

def middleLine (k n : Nat) (l u r : Wing) (code : Int) : Line :=
  ⟨middleNode k l u,middleNode (nextN n k) u r,k,code,default⟩

def recordLine (D : Book Key) (g : Stage) (t n : Nat) (l u r : Wing) : List Line :=
  let e := (highFrame g.w l u r).normal g.h
  let i := D.ix e.key
  if i < D.cells.size && e.pass then
    [middleLine t n l u r (encode D e g.h)] else []

def phase (w : Star) (k : Nat) : Stage := ⟨forward k,advance roll w k⟩

def layerAt (C : Registry) (w : Star) (k : Nat) :=
  let g := phase w k
  let left := g.prev.who C.tab C.bans
  let right := g.next.who C.tab C.bans
  (g.who C.tab C.bans).flatMap fun b =>
    let L := (left.filter fun a => adjAt C.bans g.prev.h g.prev.w a b).flatMap wings
    let R := (right.filter fun a => adjAt C.bans g.h g.w b a).flatMap wings
    L.flatMap fun v => (wings b).flatMap fun u => R.flatMap (recordLine C.D g k w.length v u)

def medium (C : Registry) (j : Nat) :=
  let w := C.M.get j
  (range w.length).flatMap (layerAt C w)

end Crown.Frame.Sight

namespace Crown.Frame
open List Col
open Class12 (D Row Rows Paint par par_perm Integral Exact roll roll_perm
  Motion Rotates Rotations on_set injective_on map_extends nodup_cons_parts
  row_sub allperm par_point par_map par_xor par_agree)
variable {r s : Row}

namespace Net
variable {T : Net five} {i j : D}
variable {a b c : Ray}

noncomputable section
open Classical

open Sight
variable {i0 : Col}
variable {sense : Bool} {axis : Col}

variable {k : Nat} {w : List Nat}

variable {i : Col} {h : Bool} {B : Bans}

variable {C : Registry} {H : Hub} {v u0 : Reader} {l : List Reader} {j : Nat}


theorem wing_mem (T : Net five) (axis : Col) (dir : Bool) (a : Ray) :
    T.viewEnd axis dir a ∈ wings (T.viewEnd axis dir a).star := by
  rw [wings,viewEnd]
  apply mem_map.mpr
  refine ⟨_,?_,rfl⟩
  simp only [Sight.tags]
  split
  next h => split;exact in_signs _;simp [show ¬10 ≤ T.val a by omega]
  · exact in_signs _

theorem read_line (t : T.Ready C) (ha : T.ok a) (h : 8 ≤ T.val a)
    (dir : Bool) (k n : Nat) :
    middleLine k n (T.beforeEnd (T.base a) dir a) (T.viewEnd (T.base a) dir a.rev)
      (T.afterEnd (T.base a) dir a) (T.ticket C.D a) ∈
    recordLine C.D (T.stage dir a) k n (T.beforeEnd (T.base a) dir a)
      (T.viewEnd (T.base a) dir a.rev) (T.afterEnd (T.base a) dir a) := by
  have u := (Book.found (t.coded a ha).1).1
  simp only [recordLine,stage,high_view ha h,common ha,unblocked ha t.best,
    decide_eq_true u,Bool.and_self,↓reduceIte]
  exact mem_cons_self

theorem phase_of (ha : T.ok a) (e : a.2=true) (dir : Bool) (k : Nat) :
    phase (T.viewStar (T.base a) dir a) k = T.stage dir (T.pace dir a k) := by
  rw [stage,pace_base ha,pace_view ha,pace_snd e];rfl

end


end Net
end Crown.Frame
