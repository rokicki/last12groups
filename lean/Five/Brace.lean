import Five.Identify

/-! The four across a rectangular edge. The four reads in the
opposite sense, so its spokes two and three face the two sixes. -/
namespace Crown.Frame.Sight
open List Col
variable {α : Type} {u v : Nat} {c : Col} {s t : Tone}

open Class12 (roll)


def braceStar : Star := mirror (roll (roll little))

def braceTest (m : Catalog) :=
  (neighbors m (socket .x false (unroll brick))).all (· == tint .z braceStar)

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

variable {m : Catalog}

def brace (T : Net F) (dir : Bool) (a : Ray) :=
  T.pace (!dir) (T.sweep (!dir) a).rev 2

theorem ok.brace (ha : T.ok a) (dir : Bool) : T.ok (T.brace dir a) :=
  (ha.sweep _).rev.pace _ _

theorem brace_base (ha : T.ok a) (e : a.2=true) (dir : Bool) :
    T.base (T.brace dir a) = Sight.rot (T.base a) .z :=
  (pace_base (ha.sweep _).rev _ _).trans (flank_base ha e _)

theorem Rect5.braced (p : T.Rect5 sense a) (c : listTest m) (k : braceTest m) :
    T.SmallE (!sense) (T.brace sense a) := by
  have ha := p.1
  have hb := ha.sweep (!sense)
  have r := relative_choice c hb (axis:=T.base a) (i:=.x) (sweep_base ha _) sense
  rw [view_backward ha,p.2.2,sweep_snd,p.2.1] at r
  have t := eq_of_beq (all_eq_true.mp k _ r)
  have z := (see_neighbor _ T (flank_base ha p.2.1 (!sense)) sense (W:=braceStar)
      (by decide) (by decide) (by decide)).mp t
  refine ⟨ha.brace _,?_,?_⟩
  · change (T.sweep _ (T.sweep _ (T.sweep (!sense) a).rev)).2 = true
    simp [p.2.1]
  · rw [brace,pace_base hb.rev,pace_view hb.rev,← mirror_view hb.rev,z]
    decide

theorem fifth_spoke (p : T.Rect5 sense a) :
    T.pace sense a 5 = T.sweep (!sense) a := by
  have h := pace_prev p.1 sense (k:=0) (by rw [rect_six p];decide)
  rw [rect_six p] at h
  exact h

theorem brace_two (p : T.Rect5 sense a) (q : T.SmallE (!sense) (T.brace sense a)) :
    T.pace (!sense) (T.brace sense a) 2 = (T.pace sense a 5).rev := by
  have z := little_four q
  rw [brace,pace_val (p.1.sweep _).rev] at z
  have e := pace_end (p.1.sweep (!sense)).rev (!sense)
  rw [z] at e
  rw [fifth_spoke p]
  exact e

theorem second_spoke (ha : T.ok a) (dir : Bool) :
    T.pace dir (T.lead dir a) 2 = T.sweep dir a.rev := by
  change T.sweep dir (T.sweep dir (T.lead dir a)) = _
  rw [lead_back ha]

theorem brace_three (p : T.Rect5 sense a) (q : T.SmallE (!sense) (T.brace sense a)) :
    T.pace (!sense) (T.brace sense a) 3 = (T.pace sense (T.lead sense a) 2).rev := by
  change T.sweep (!sense) (T.pace (!sense) (T.brace sense a) 2) = _
  rw [brace_two p q,fifth_spoke p,over_flank p.1,Bool.not_not,second_spoke p.1]

theorem brace_inj (p : T.Rect5 sense a) (q : T.SmallE (!sense) (T.brace sense a))
    (r : T.Rect5 sense b) (s : T.SmallE (!sense) (T.brace sense b))
    (e : T.brace sense a = T.brace sense b) : a=b := by
  have h := congrArg (fun v => T.pace (!sense) v 2) e
  simp only [brace_two p q,brace_two r s,fifth_spoke p,fifth_spoke r] at h
  have z := congrArg (fun v : Ray => T.sweep sense v.rev) h
  simpa only [Ray.rev_rev,sweep_unback p.1,sweep_unback r.1] using z

end


end Net
end Crown.Frame
