import Five.Docks

/-! Assemble the view of a whole group. A further record may
be connected at any indicated spoke. -/
namespace Crown.Frame.Sight
open List Col
variable {α : Type} {u v : Nat} {c : Col} {s t : Tone}

open Class12 (roll)


def Dock.notes (d : Dock) (g : Low) :=
  (g.rose.turn d.axis).notes d.root d.axis true

def Dock.more (d : Dock) (g : Low) (k : Nat) (p : Rose) :=
  let a := advanceTo d.axis d.root k
  let f := forward k
  let i := nextCol f d.axis
  joinAt a d.axis f (Star.now ((g.fromPos k).rose.turn d.axis).center) (p.turn i)

def together (full : Bool) (gs : List Low) :=
  paths full ++ (gs.zip (docks full)).flatMap (fun z => z.2.notes z.1)

def badGroup (gs : List Low) := clash (together (gs.length == 6) gs) (some [0])

def cannotMeet (gs : List Low) (j k : Nat) (p : Rose) :=
  let full := gs.length == 6
  let d := peek (docks full) j
  clash (together full gs ++ d.more (peek gs j) k p) (some [0])

variable {β γ : Type}
theorem zip_map_inputs (l : List α) (r : List β) (f : α → γ) :
    (l.map f).zip r = (l.zip r).map (fun z => (f z.1,z.2)) := by
  induction l generalizing r <;> cases r <;> simp_all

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

variable {m : Chamber T} {u : Nat} {H : Hub} {C : Catalog} {d : Dock} {v : Reader}

def readAt (T : Net F) (v : Reader) := T.actualLow v.2 v.1
def positioned (T : Net F) (v : Reader) (k : Nat) := T.pace v.2 v.1 k

theorem Docked.notes (l : T.Docked axis m v d) :
    Truth (T.world axis) m (d.notes (T.readAt v)) := by
  obtain ⟨ha,e,q,f⟩ := l
  have p := actual_rose ha v.2
  rw [q] at p
  have g := p.turn.notes ha f q
  rw [e] at g;exact g

theorem Docked.follow (l : T.Docked axis m v d)
    {dir : Bool} {p : Rose} (e : T.Admits (T.base (T.positioned v k).rev) dir
      (T.positioned v k).rev p) : Truth (T.world axis) m (d.more (T.readAt v) k p) := by
  obtain ⟨ha,h,q,f⟩ := l
  have xq := pace_locate ha h f q k
  have hb := ha.pace v.2 k
  have r := (pace_base ha v.2 k).trans q
  unfold positioned at e
  rw [at_next hb r] at e
  have y := e.turn.join hb xq r
  rw [pace_snd h] at y
  have z := actual_rose hb v.2
  rw [r] at z
  rw [Dock.more,readAt,actual_pos ha,z.turn.1,view_now hb]
  exact y

def readingsAt (T : Net F) (H : Hub) := (T.team H).map T.readAt

theorem team_size (T : Net F) (H : Hub) : (T.team H).length = (if H.full then 6 else 3) := by
  cases e : H.full <;> simp [team,rects,spans,e]

theorem team_flag (T : Net F) (H : Hub) : ((T.readingsAt H).length == 6) = H.full := by
  cases e : H.full <;> simp [readingsAt,team_size,e]

theorem team_length (T : Net F) (H : Hub) : (T.team H).length = (docks H.full).length := by
  cases e : H.full <;> simp [docks,team_size,e]

theorem IsHub.together (q : T.IsHub H) (g : listTest C) (k : braceTest C) :
    Truth (T.world (T.base H.a)) q.root (Sight.together H.full (T.readingsAt H)) := by
  rw [Sight.together,readingsAt,zip_map_inputs]
  refine truth_append.mpr ⟨paths_true _,?_⟩
  intro t h
  obtain ⟨_,j,l⟩ := mem_flatMap.mp h
  obtain ⟨v,e,rfl⟩ := mem_map.mp j
  exact (q.all_docked g k v e).notes _ l

end


end Net
end Crown.Frame
