import Five.Medium
/-! Every actual transition at an eight or ten is generated. -/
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


theorem step_left (t : T.Ready C) (ha : T.ok a) (dir : Bool) :
    T.beforeEnd (T.base a) dir a ∈
      (((T.stage dir a).prev.who C.tab C.bans).filter fun l =>
        adjAt C.bans (T.stage dir a).prev.h (T.stage dir a).prev.w l
          (T.viewEnd (T.base a) dir a.rev).star).flatMap wings := by
  rw [stage_prev ha]
  have hb := ha.sweep (!dir)
  have z := adj_at t.best t.avoid hb dir
  rw [afterEnd,sweep_unback ha,sweep_base ha] at z
  have w := option_at t.list t.best t.avoid hb dir
  rw [sweep_base ha] at w
  simp only [Stage.who,stage,sweep_base ha]
  exact over_cases (mem_filter.mpr ⟨w,z⟩) (wing_mem _ _ _ _)

theorem step_right (t : T.Ready C) (ha : T.ok a) (dir : Bool) :
    T.afterEnd (T.base a) dir a ∈
      (((T.stage dir a).next.who C.tab C.bans).filter fun r =>
        adjAt C.bans (T.stage dir a).h (T.stage dir a).w
          (T.viewEnd (T.base a) dir a.rev).star r).flatMap wings := by
  rw [stage_next ha]
  have z := adj_at t.best t.avoid ha dir
  have w := option_at t.list t.best t.avoid (ha.sweep dir) dir
  rw [sweep_base ha] at w
  simp only [Stage.who,stage,sweep_base ha]
  exact over_cases (mem_filter.mpr ⟨w,z⟩) (wing_mem _ _ _ _)

def mediumAt (T : Net five) (C : Registry) (dir : Bool) (a : Ray) (k : Nat) :=
  middleLine k (T.val a) (T.beforeEnd (T.base a) dir a) (T.viewEnd (T.base a) dir a.rev)
    (T.afterEnd (T.base a) dir a) (T.ticket C.D a)

theorem medium_in (t : T.Ready C) (ha : T.ok a) (e : a.2=true) (u : 8 ≤ T.val a)
    (h : C.M.get j = T.viewStar (T.base a) sense a) (v : k<T.val a) :
    T.mediumAt C sense (T.pace sense a k) k ∈ medium C j := by
  have hb := ha.pace sense k
  rw [medium,h,view_len]
  apply over_cases (mem_range.mpr v)
  rw [layerAt,phase_of ha e,view_len,mediumAt,pace_val ha]
  exact over_cases (option_at t.list t.best t.avoid hb sense)
    (over_cases (step_left t hb sense) (over_cases (wing_mem _ _ _ _)
      (over_cases (step_right t hb sense)
        (read_line t hb (by rw [pace_val ha];exact u) sense _ _))))

theorem medium_step (T : Net five) (C : Registry) (a : Ray) (dir : Bool) (k : Nat) :
    (T.mediumAt C dir a k).code = T.ticket C.D a ∧ (T.mediumAt C dir a k).pos = k :=
  ⟨rfl,rfl⟩

theorem medium_fit (ha : T.ok a) (C : Registry) (dir : Bool) (v : k<T.val a) :
    (T.mediumAt C dir (T.pace dir a k) k).dst =
      (T.mediumAt C dir (T.pace dir a (nextN (T.val a) k)) (nextN (T.val a) k)).src := by
  have hb := ha.pace dir k
  simp only [pace_next ha dir v,mediumAt,middleLine,pace_val ha,sweep_base hb,
    beforeEnd,afterEnd,sweep_back hb]

end


end Net
end Crown.Frame
