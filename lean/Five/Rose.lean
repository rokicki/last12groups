import Five.Forced
/-! Reading a center and a selection of its neighbors. A blank
neighbor is always allowed when proving a negative test. -/
namespace Crown.Frame.Sight
open List Col
variable {α : Type} {u v : Nat} {c : Col} {s t : Tone}

variable {W : World α} {a : α} {k m : Cell} {L : List Fact}

open Class12 (roll)
structure Rose where
  center : Star
  near : List Star
  deriving DecidableEq, Repr, Inhabited

def Rose.shift (g : Rose) : Rose := ⟨roll g.center,roll g.near⟩
def Rose.prev (g : Rose) : Rose := ⟨unroll g.center,unroll g.near⟩

def extend (i : Col) (u : Nat) (h : Bool) (q : (Dot × Dot) × Star) : List Fact :=
  if q.2.isEmpty then forced i u h q.1
  else fan (addr u (spoke i h)) (nextCol h i) (!h) q.2

def Rose.notes (g : Rose) (u : Nat) (i : Col) (h : Bool) :=
  wheel i (fun q : (Dot × Dot) × Star => q.1.2.tone) (extend i) u u h
    (((unroll g.center).zip g.center).zip g.near)

def skip (g : Rose) := clash (g.notes 0 Col.x true) none

end Crown.Frame.Sight

namespace Crown.Frame
open List Col
open Class12 (D Row Rows Paint par par_perm Integral Exact roll roll_perm
  Motion Rotates Rotations on_set injective_on map_extends nodup_cons_parts
  row_sub allperm par_point par_map par_xor par_agree)
variable {d : Job} {F : Frame d} {u : F.Names} {P Q : Rows} {r s : Row} {n : Int}

namespace Net
variable {T : Net F} {i j : D}
variable {a b c : Ray}

noncomputable section
open Classical

open Sight
variable {i0 : Col}
variable {sense : Bool} {axis : Col}

variable {m : Chamber T} {u : Nat} {i : Col} {g : Rose}

def Admits (T : Net F) (axis : Col) (sense : Bool) (a : Ray) (g : Rose) : Prop :=
  g.center = T.viewStar axis sense a ∧ ∃ f : Ray → Star,
    g.near = (T.course sense a).map f ∧
    ∀ b ∈ T.course sense a, f b = [] ∨ f b = T.viewStar axis sense b.rev

theorem Admits.shift (e : T.Admits axis sense a g) (ha : T.ok a) :
    T.Admits axis sense (T.sweep sense a) g.shift := by
  obtain ⟨k,f,l,p⟩ := e
  exact ⟨by rw [Rose.shift,k,view_shift ha],
    f,by rw [Rose.shift,l,course_sweep ha,Class12.roll_map],
    by rw [course_sweep ha];exact fun b h => p b ((roll_perm _).subset h)⟩

theorem Admits.prev (e : T.Admits axis sense a g) (ha : T.ok a) :
    T.Admits axis sense (T.sweep (!sense) a) g.prev := by
  obtain ⟨k,f,l,p⟩ := e
  exact ⟨by rw [Rose.prev,k,view_backward ha],
    f,by rw [Rose.prev,l,course_backward ha,unroll_map],
    by rw [course_backward ha];exact fun b h => p b ((unroll_perm _).subset h)⟩

theorem Admits.notes (e : T.Admits axis sense a g)
    (ha : T.ok a) (l : (T.world axis).locate m u = ha.front sense)
    (q : T.base a = Sight.rot axis i) :
    Truth (T.world axis) m (g.notes u i a.2) := by
  obtain ⟨k,f,j,p⟩ := e
  rw [Rose.notes,k,j,viewStar,unroll_map,← back_map ha,map_map,zip_eq_zipWith,zip_eq_zipWith,
    zipWith_map,zipWith_self,zipWith_map,zipWith_self]
  refine wheel_good ha l q (fun _ _ => rfl) ?_
  intro r hr t n h
  have y := (same_origin t ha (course_mem ha hr).2).trans q
  unfold Sight.extend
  split
  · exact forced_true t h y
  next ne =>
    have w : f r ≠ [] := fun z => ne (List.isEmpty_iff.mpr z)
    change Truth _ _ (Sight.fan _ _ _ (f r))
    rw [(p r hr).resolve_left w]
    exact fan_true t.rev (rev_locate t h y) (at_next t y)

theorem Admits.allowed {T : Net five} (e : T.Admits (T.base a) sense a g)
    (ha : T.ok a) (h : a.2 = true) : skip g = false := by
  have k := e.notes ha (m:=ha.front sense) (u:=0) (World.base _ _) (i:=Col.x) rfl
  rw [h] at k
  exact safe_view k none

end


end Net
end Crown.Frame
