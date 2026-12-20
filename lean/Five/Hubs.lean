import Five.Kinds

/-! Each selected triangle gets one representative. A triple starts
at color x. A pair starts at the vertex followed by the other six. -/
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


structure Hub where
  a : Ray
  dir : Bool
  full : Bool
  deriving Inhabited, DecidableEq

variable {H J : Hub} {m : Catalog}

def second (T : Net F) (H : Hub) := T.lead H.dir H.a
def thirdAt (T : Net F) (H : Hub) := T.trailEnd H.dir H.a

def rects (T : Net F) (H : Hub) :=
  if H.full then [H.a,T.second H,T.thirdAt H] else [H.a,T.second H]
def spans (T : Net F) (H : Hub) := if H.full then T.rects H else [H.a]

structure IsHub (T : Net F) (H : Hub) : Prop where
  fst : T.Rect5 H.dir H.a
  snd : T.Rect5 H.dir (T.second H)
  more : H.full=true → T.Rect5 H.dir (T.thirdAt H)
  high : H.full=false → 8 ≤ T.val (T.thirdAt H)
  start : H.full=true → T.base H.a = .x

namespace IsHub
variable (p : T.IsHub H)
include p

theorem rect (h : a ∈ T.rects H) : T.Rect5 H.dir a := by
  rw [rects] at h
  split at h
  next e =>
    simp at h
    rcases h with rfl|rfl|rfl
    · exact p.fst
    · exact p.snd
    · exact p.more e
  · simp at h; rcases h with rfl|rfl
    · exact p.fst
    · exact p.snd

theorem second_col : T.base (T.second H) = succ (T.base H.a) := by
  rw [second,lead_col p.fst.1,p.fst.2.1];rfl
theorem third_col : T.base (T.thirdAt H) = pred (T.base H.a) := by
  rw [thirdAt,trail_col p.fst.1,p.fst.2.1];rfl

theorem at_first (h : H.full=false) : T.role H.dir H.a = 1 :=
  role_one p.fst p.snd (p.high h)
theorem at_second (h : H.full=false) : T.role H.dir (T.second H) = 2 :=
  role_two p.snd (by rw [second,trail_lead p.fst.1];exact p.fst)
    (by rw [second,lead_lead p.fst.1];exact p.high h)

theorem at_three (h : H.full=true) (e : a ∈ T.rects H) : T.role H.dir a = 3 := by
  simp only [rects,h,↓reduceIte,mem_cons,not_mem_nil,or_false] at e
  rcases e with rfl|rfl|rfl
  · exact role_three p.fst p.snd (p.more h)
  · exact role_three p.snd (by rw [second,lead_lead p.fst.1];exact p.more h)
      (by rw [second,trail_lead p.fst.1];exact p.fst)
  · exact role_three (p.more h) (by rw [thirdAt,lead_trail p.fst.1];exact p.fst)
      (by rw [thirdAt,trail_trail p.fst.1];exact p.snd)

theorem first_role : T.role H.dir H.a = (if H.full then 3 else 1) := by
  cases k : H.full
  · exact p.at_first k
  · exact p.at_three k (by simp [rects,k])

theorem second_role : T.role H.dir (T.second H) = (if H.full then 3 else 2) := by
  cases k : H.full
  · exact p.at_second k
  · exact p.at_three k (by simp [rects,k])

theorem recovers (e : a ∈ T.rects H) :
    H.full = (T.role H.dir a == 3) ∧
    H.a = (if H.full then
      match T.base a with
      | .x => a
      | .y => T.trailEnd H.dir a
      | .z => T.lead H.dir a
    else if T.role H.dir a = 1 then a else T.trailEnd H.dir a) := by
  cases f : H.full
  · simp [rects,f] at e
    rcases e with rfl|rfl
    · simp [p.at_first f]
    · rw [p.at_second f]
      simp [second,trail_lead p.fst.1]
  · rw [p.at_three f e]
    simp [rects,f] at e
    rcases e with rfl|rfl|rfl
    · simp [p.start f]
    · rw [p.second_col,p.start f]
      change _ ∧ H.a = T.trailEnd H.dir (T.second H)
      exact ⟨rfl,(trail_lead p.fst.1 H.dir).symm⟩
    · rw [p.third_col,p.start f]
      change _ ∧ H.a = T.lead H.dir (T.thirdAt H)
      exact ⟨rfl,(lead_trail p.fst.1 H.dir).symm⟩

theorem common_rect (q : T.IsHub J) (u : a ∈ T.rects H) (v : b ∈ T.rects J)
    (e : T.home a = T.home b) : H=J := by
  obtain ⟨rfl,d⟩ := (p.rect u).unique (q.rect v) rigid_brick e
  obtain ⟨f,y⟩ := p.recovers u
  obtain ⟨g,z⟩ := q.recovers v
  rw [d] at f y
  have n := f.trans g.symm
  rw [n] at y
  have r := y.trans z.symm
  cases H;cases J;congr

end IsHub

end


end Net
end Crown.Frame
