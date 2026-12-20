import Five.Blocked
import Five.Book

/-! A high-high edge has two independently enumerable flanks. -/
namespace Crown.Frame.Sight
open List Col
variable {α : Type} {u v : Nat} {c : Col} {s t : Tone}

open Class12 (roll)


def shores : List (Star × Tone) :=
  singles.map (fun s => ([],s)) ++
  ((distinct (colors.flatMap fun i => signs.flatMap fun dir =>
    (lowStars .C5 (rot i .z) true).map (restar (inv i) dir))).filter fun w =>
       !(Star.flag w) && !(Star.flag (unroll w))).map (fun w => (w,Star.was w))

def surfKeys (D : Book Key) : Bool :=
  shores.all fun l => shores.all fun r =>
    !(decide (order l.2 < order r.2) && apart l.2 r.2) ||
    (D.hit ⟨[],[],l.1,mirror r.1,l.2,r.2,none,none⟩ &&
     decide (0 < D.ix ⟨[],[],l.1,mirror r.1,l.2,r.2,none,none⟩))

theorem apart_dye (i : Col) {p q : Tone} (e : apart p q) : apart (dye i p) (dye i q) := by
  apply (apart_iff _ _).mpr
  intro l h k
  rw [← hue_back i l,dye_fixed] at h k
  exact (apart_iff _ _).mp e _ h k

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


theorem flank_base (ha : T.ok a) (e : a.2=true) (dir : Bool) :
    T.base (T.sweep dir a).rev = Sight.rot (T.base a) .z := by
  rw [across,sweep_snd,sweep_base ha,e]
  rfl

theorem plain_after (ha : T.ok a) (p : T.free a) (dir : Bool)
    (v : T.val (T.sweep dir a).rev ≠ 4) (axis : Col) :
    dye (inv axis) (T.viewTone dir a) ∈ singles := by
  cases dir
  · change T.val (T.prev a).rev ≠ 4 at v
    rw [prev_apex ha] at v
    change dye _ (T.offer a.rev) ∈ _
    rw [offer_plain ⟨p.rev,v⟩];exact in_singles _
  · change dye _ (T.offer a) ∈ _
    rw [offer_plain ⟨p,v⟩];exact in_singles _

theorem before_shore (ha : T.ok a) (e : a.2=true) (p : T.free a) (dir : Bool) :
    ((T.beforeEnd (T.base a) dir a).star,dye (inv (T.base a)) (T.viewTone dir a.rev)) ∈ shores := by
  let b := T.sweep (!dir) a
  have hb := ha.sweep (!dir)
  rw [shores,mem_append,beforeEnd,viewEnd]
  split
  next h =>
    right
    have k := short_type hb.rev h
    rw [flank_base ha e,Ray.rev_snd,sweep_snd,e] at k
    have j : T.viewStar (T.base a) dir b.rev ∈ distinct (colors.flatMap fun i =>
        signs.flatMap fun dir => (lowStars .C5 (Sight.rot i .z) true).map
          (restar (inv i) dir)) := by
      rw [mem_distinct,← restar_view hb.rev]
      exact over_cases (in_colors (T.base a)) (over_cases (in_signs dir) (mem_map_of_mem k))
    apply mem_map.mpr
    refine ⟨_,mem_filter.mpr ⟨j,?_⟩,?_⟩
    · have l := over_flank ha (!dir)
      rw [Bool.not_not] at l
      simp only [b,← view_backward hb.rev,view_flag hb.rev,view_flag (ha.rev.sweep dir).rev,
        Ray.rev_rev,l,sweep_val ha,sweep_val ha.rev]
      simp [p.1,p.2]
    · rw [view_was hb.rev,Ray.rev_rev,viewTone_before ha]
  next h =>
    left
    rw [viewTone_rev]
    exact mem_map_of_mem (plain_after ha p (!dir) (by omega) _)

theorem canonical_edge (ha : T.ok a) (e : a.2=true) :
    ∃ dir, T.identifier a = T.edgeView (T.base a) dir a ∧
      order (T.edgeView (T.base a) dir a).p < order (T.edgeView (T.base a) dir a).q := by
  rw [← common ha true,e,Sight.Edge.normal,Sight.Edge.direct,ite_eq_left rfl,Sight.Edge.canon]
  split
  next h => exact ⟨true,rfl,h⟩
  next h =>
    have k := mt order_inj (view_ne ha (T.base a) true)
    refine ⟨false,edge_mirror ha _ true,?_⟩
    rw [← show (T.edgeView (T.base a) true a).mirror = T.edgeView (T.base a) false a from
      edge_mirror ha _ true]
    change order (T.edgeView (T.base a) true a).q < order (T.edgeView (T.base a) true a).p
    exact Nat.lt_of_le_of_ne (Nat.le_of_not_gt h) k

theorem far_key {D : Book Key} (h : surfKeys D)
    (ha : T.ok a) (e : a.2=true) (u : 8 ≤ T.val a) (v : 8 ≤ T.val a.rev) :
    D.hit (T.identifier a).key ∧ 0 < D.ix (T.identifier a).key := by
  obtain ⟨dir,k,w⟩ := canonical_edge ha e
  have p : T.free a := ⟨by omega,by omega⟩
  have l := before_shore ha e p dir
  have r := before_shore ha e p (!dir)
  simp only [beforeEnd,Bool.not_not,viewTone_rev] at r
  have rr : mirror (T.viewEnd (T.base a) (!dir) (T.sweep dir a).rev).star =
      (T.viewEnd (T.base a) dir (T.sweep dir a).rev).star := by
    have f := viewEnd_mirror (ha.sweep dir).rev (T.base a) (!dir)
    rw [Bool.not_not] at f
    exact congrArg Wing.star f
  unfold surfKeys at h
  have q := all_eq_true.mp (all_eq_true.mp h _ l) _ r
  have j : apart (T.viewTone dir a.rev) (T.viewTone dir a) := by
    cases dir
    · simpa only [viewTone,Bool.false_eq_true,↓reduceIte,Ray.rev_rev] using free_apart ha p
    · simpa only [Ray.rev_rev,viewTone,↓reduceIte] using free_apart ha.rev p.rev
  change order (dye _ (T.viewTone dir a.rev)) < order (dye _ (T.viewTone dir a)) at w
  simp only [beforeEnd,rr,decide_eq_true w,apart_dye _ j,Bool.and_self,Bool.not_true,
    Bool.false_or,Bool.and_eq_true,decide_eq_true_eq] at q
  rw [k]
  have y : (T.edgeView (T.base a) dir a).key =
      ⟨[],[],(T.beforeEnd (T.base a) dir a).star,(T.afterEnd (T.base a) dir a).star,
        dye (inv (T.base a)) (T.viewTone dir a.rev),dye (inv (T.base a)) (T.viewTone dir a),
        none,none⟩ := by
    simp [Sight.Edge.key,edgeView,viewEnd,shade,beforeEnd,afterEnd,show ¬T.val a ≤ 6 by omega,
      show ¬T.val a.rev ≤ 6 by omega,p.1,p.2]
  rw [y];exact q

end


end Net
end Crown.Frame
