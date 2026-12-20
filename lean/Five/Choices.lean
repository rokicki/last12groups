import Five.Local

/-! For a normalized record, look at all absolute placements.
One valid placement suffices. -/
namespace Crown.Frame.Sight
open List Col
variable {α : Type} {u v : Nat} {c : Col} {s t : Tone}

open Class12 (roll)

structure Lens where
  i : Col
  sense : Bool
  deriving Repr, Inhabited

def lenses := colors.flatMap fun i => signs.map (Lens.mk i)

theorem in_lenses (i : Col) (h : Bool) : Lens.mk i h ∈ lenses :=
  over_cases (in_colors _) (mem_map_of_mem (in_signs h))

def Lens.gap (p : Lens) (B : Bans) (h : Bool) (w u : Star) :=
  let a := restar p.i p.sense w
  clearSide B p.i h a (restar p.i p.sense u) &&
    (!(w.length == 10 && u.isEmpty) || allowed p.i h a [8])

def Lens.step (p : Lens) (B : Bans) (h : Bool) (w u v : Star) :=
  let a := restar p.i p.sense w
  let b := restar p.i p.sense u
  let c := restar p.i p.sense v
  if p.sense then checkPair B p.i h a b c
  else checkPair B p.i (!h) (unroll a) c b

def Lens.out (p : Lens) (w u v : Star) :=
  let a := restar p.i p.sense w
  let b := restar p.i p.sense u
  let c := restar p.i p.sense v
  let t := if p.sense then rawOut p.i a b c else rawOut p.i (unroll a) c b
  t.map (dye (inv p.i))

def optionsAt (m : Catalog) (B : Bans) (h : Bool) (w : Star) :=
  (distinct (neighbors m (socket .x h w))).filter (fun u => lenses.any (fun p => p.gap B h w u))

def adjAt (B : Bans) (h : Bool) (w u v : Star) :=
  lenses.any (fun p => p.step B h w u v)

def outerAt (w u v : Star) :=
  distinct (lenses.flatMap fun p => p.out w u v)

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

theorem high_here (_ha : T.ok a) (v : 8 ≤ T.val a.rev) : T.known a [8] := by
  intro j _
  cases j
  · right;change 8 = min (T.val a.rev) 8;omega
  · left;rfl

theorem gap_true (t : T.Best) (g : T.Avoids B) (ha : T.ok a) (dir : Bool) :
    (Lens.mk (T.base a) dir).gap B a.2 (T.viewStar (T.base a) dir a)
      (T.viewEnd (T.base a) dir a.rev).star := by
  simp only [Lens.gap,restore_view ha,viewEnd_restore ha.rev,side_clear g ha,
    Bool.true_and,view_len]
  by_cases h : 8 ≤ T.val a.rev
  · simp only [permitted t ha (high_here ha h),Bool.or_true]
  have e := viewEnd_high ha.rev (T.base a) dir
  unfold Wing.high at e
  rw [e,decide_eq_false h]
  simp

theorem option_at {m : Catalog} (c : listTest m) (t : T.Best) (g : T.Avoids B)
    (ha : T.ok a) (dir : Bool) :
    (T.viewEnd (T.base a) dir a.rev).star ∈ optionsAt m B a.2 (T.viewStar (T.base a) dir a) :=
  mem_filter.mpr ⟨mem_distinct.mpr (relative_choice c ha rfl dir),
    any_eq_true.mpr ⟨_,in_lenses _ _,gap_true t g ha dir⟩⟩

theorem adj_at (t : T.Best) (g : T.Avoids B) (ha : T.ok a) (dir : Bool) :
    adjAt B a.2 (T.viewStar (T.base a) dir a)
      (T.viewEnd (T.base a) dir a.rev).star (T.afterEnd (T.base a) dir a).star := by
  refine any_eq_true.mpr ⟨_,in_lenses (T.base a) dir,?_⟩
  simp only [Lens.step,afterEnd,restore_view ha,viewEnd_restore ha.rev,
    viewEnd_restore (ha.sweep dir).rev]
  cases dir
  · have q := pair_pass t g ha.prev
    rw [prev_base ha,prev_snd,prev_star ha,spin_prev ha] at q
    exact q
  · exact pair_pass t g ha

theorem outer_at (ha : T.ok a) (v : T.val a = 4) (dir : Bool) :
    dye (inv (T.base a)) (T.viewOuter dir a) ∈ outerAt (T.viewStar (T.base a) dir a)
      (T.viewEnd (T.base a) dir a.rev).star (T.afterEnd (T.base a) dir a).star := by
  apply mem_distinct.mpr
  refine over_cases (in_lenses (T.base a) dir) ?_
  simp only [Lens.out,afterEnd,restore_view ha,viewEnd_restore ha.rev,
    viewEnd_restore (ha.sweep dir).rev]
  apply mem_map_of_mem
  cases dir
  · have q := raw_outer ha.prev ((prev_val ha).trans v)
    rw [prev_base ha,prev_star ha,spin_prev ha] at q
    exact q
  · exact raw_outer ha v

end


end Net
end Crown.Frame
