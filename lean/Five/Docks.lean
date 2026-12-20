import Five.Landing

/-! All the member views can be issued from one starting face. -/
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

theorem dock_rect (p : T.Rect5 sense a) (e : T.base a = Sight.rot axis i)
    (l : m = p.1.front sense) : T.Docked axis m (a,sense) (major i) :=
  ⟨p.1,p.2.1,e,(World.base _ _).trans l⟩

namespace IsHub
variable (p : T.IsHub H)
def root (p : T.IsHub H) : Chamber T := p.fst.1.front H.dir

include p
theorem all_docked (g : listTest C) (k : braceTest C) :
    ∀ z ∈ (T.team H).zip (docks H.full), T.Docked (T.base H.a) p.root z.1 z.2 := by
  have i := dock_rect p.fst (axis:=T.base H.a) (i:=.x) rfl (m:=p.root) rfl
  have j : p.root = p.snd.1.front H.dir := (front_lead p.fst.1 H.dir).symm
  have f := dock_rect p.snd (axis:=T.base H.a) (i:=.y) p.second_col j
  have h := dock_brace p.fst (p.fst.braced g k) (axis:=T.base H.a)
    (i:=.x) rfl (m:=p.root) rfl
  cases e : H.full
  · simp only [team,rects,spans,docks,e,Bool.false_eq_true,↓reduceIte,map_cons,
      map_nil,cons_append,nil_append,zip_cons_cons,zip_nil_left,forall_mem_cons]
    exact ⟨i,f,h,by simp⟩
  · have l : p.root = (p.more e).1.front H.dir := (front_side p.fst.1 H.dir).symm
    have r := dock_rect (p.more e) (axis:=T.base H.a) (i:=.z) p.third_col l
    have s := dock_brace p.snd (p.snd.braced g k) (axis:=T.base H.a)
      (i:=.y) p.second_col j
    have t := dock_brace (p.more e) ((p.more e).braced g k) (axis:=T.base H.a)
      (i:=.z) p.third_col l
    simp only [team,spans,rects,docks,e,↓reduceIte,map_cons,map_nil,cons_append,
      nil_append,zip_cons_cons,zip_nil_left,forall_mem_cons]
    exact ⟨i,f,r,h,s,t,by simp⟩

end IsHub

end


end Net
end Crown.Frame
