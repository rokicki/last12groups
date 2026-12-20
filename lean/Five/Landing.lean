import Five.Families

/-! Addresses along a fan. Every start is a positive ray.
The two steps to the start of an adjoining E-fan are recorded too. -/
namespace Crown.Frame.Sight
open List Col
variable {α : Type} {u v : Nat} {c : Col} {s t : Tone}

open Class12 (roll)


def advanceTo (i : Col) (u : Nat) : Nat → Nat
  | 0 => u
  | k+1 => addr (advanceTo i u k) (spoke i (forward (k+1)))

structure Dock where
  axis : Col
  root : Nat
  deriving Repr, Inhabited, DecidableEq

def major (i : Col) : Dock := ⟨i,0⟩
def minor (i : Col) : Dock := ⟨pred i,advanceTo (pred i) (addr 0 i) 2⟩
def pathE (i : Col) : List Fact :=
  let j := pred i
  let u := addr 0 i
  let v := addr u (pred j)
  connection u v (pred j) ++ connection v (addr v j) j

theorem pathE_true {W : World α} {a : α} (i : Col) : Truth W a (pathE i) :=
  truth_append.mpr ⟨truth_connection _ _ _ _,truth_connection _ _ _ _⟩

def docks (large : Bool) := if large then
    [major .x,major .y,major .z,minor .x,minor .y,minor .z]
  else [major .x,major .y,minor .x]

def paths (large : Bool) := if large then pathE .x ++ pathE .y ++ pathE .z else pathE .x

theorem paths_true {W : World α} {a : α} (h : Bool) : Truth W a (paths h) := by
  cases h
  · exact pathE_true _
  · exact truth_append.mpr ⟨truth_append.mpr ⟨pathE_true _,pathE_true _⟩,pathE_true _⟩

end Crown.Frame.Sight

namespace Crown.Frame
open List Col
open Class12 (D Row Rows Paint par par_perm Integral Exact roll roll_perm
  Motion Rotates Rotations on_set injective_on map_extends nodup_cons_parts
  row_sub allperm par_point par_map par_xor par_agree)
variable {F : Frame .C5} {u : F.Names} {P Q : Rows} {r s : Row} {n : Int}

namespace Net
variable {T : Net F} {i j : D}
variable {a b c : Ray}

noncomputable section
open Classical

open Sight
variable {i0 : Col}
variable {sense : Bool} {axis : Col}

variable {k : Nat} {w : List Nat}

variable {i : Col} {h : Bool} {B : Bans}

variable {m : Chamber T} {u : Nat} {H : Hub} {C : Catalog}

theorem pace_locate (ha : T.ok a) (e : a.2=true)
    (l : (T.world axis).locate m u = ha.front sense)
    (q : T.base a = Sight.rot axis i) (k : Nat) :
    (T.world axis).locate m (advanceTo i u k) = (ha.pace sense k).front sense := by
  induction k with
  | zero => exact l
  | succ k ih =>
    have hb := ha.pace sense k
    have hr := hb.sweep sense
    have j : T.base (T.sweep sense (T.pace sense a k)) = Sight.rot axis i := by
      rw [sweep_base hb,pace_base ha,q]
    have v := at_spoke hr j
    rw [sweep_snd,pace_snd e,← forward_succ] at v
    rw [advanceTo,World.walk,ih,← front_side hb sense,front_step hr.rev sense _ _ v,
      front_rev hr.rev,front_rev hr,Bool.not_not]
    rfl

def Docked (T : Net F) (axis : Col) (m : Chamber T) (r : Reader) (d : Dock) : Prop :=
  ∃ h : T.ok r.1, r.1.2=true ∧ T.base r.1=Sight.rot axis d.axis ∧
    (T.world axis).locate m d.root = h.front r.2

theorem dock_brace (p : T.Rect5 sense a) (q : T.SmallE (!sense) (T.brace sense a))
    (e : T.base a = Sight.rot axis i) (l : m = p.1.front sense) :
    T.Docked axis m (T.brace sense a,!sense) (minor i) := by
  have v := brace_base p.1 p.2.1 sense
  have y : T.base (T.brace sense a) = Sight.rot axis (pred i) := by
    rw [v,e,rot_pred]; rfl
  let b := T.sweep (!sense) a
  have hb := p.1.sweep (!sense)
  have k : (T.world axis).locate m (addr 0 i) = hb.rev.front (!sense) := by
    have f := rev_locate p.1 (m:=m) (u:=0) (by rw [World.base,l]) e
    rw [show spoke i a.2 = i by rw [p.2.1];rfl] at f
    have d := front_side p.1 (!sense)
    rw [front_rev p.1] at f
    exact f.trans d.symm
  have r : T.base b.rev = Sight.rot axis (pred i) := by
    rw [← y,brace,pace_base hb.rev]
  have d := pace_locate hb.rev (by simp [p.2.1]) k r 2
  have f : T.pace (!sense) b.rev 2 = T.brace sense a := rfl
  exact ⟨q.1,q.2.1,y,d.trans (front_eq _ _ _ f)⟩

end


end Net
end Crown.Frame
