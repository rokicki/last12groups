import Five.Spokes

/-! Read an edge from three neighboring spokes. At a high center
the two outer tones at a marked spoke lie just outside the pair. -/
namespace Crown.Frame.Sight
open List Col
variable {α : Type} {u v : Nat} {c : Col} {s t : Tone}

open Class12 (roll)

def window (a b l r : Wing) (p q e f : Tone) : Edge :=
  let showExtra := (a.four && b.high) || (b.four && a.high)
  ⟨a,b,l,r,p,q,if showExtra then some e else none,if showExtra then some f else none⟩

def host (w : Star) : Wing := ⟨if w.length ≤ 6 then w else [],10 ≤ w.length⟩

def frame (w : Star) (l b r : Wing) (e f : Tone) :=
  window (host w) b l r (Star.was w) (Star.now w)
    (if b.four then Star.leftOut w else e) (if b.four then Star.rightOut w else f)

def lowFrame (w : Star) (l b r : Wing) (e f : Tone) :=
  window (host w) b l r (Star.was w) (Star.now w) e f

def highFrame (w : Star) (l b r : Wing) :=
  window (host w) b l r (Star.was w) (Star.now w) (Star.leftOut w) (Star.rightOut w)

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

theorem opposite_outer (ha : T.ok a) (dir : Bool) :
    T.viewOuter (!dir) a.rev = T.viewTone dir (T.sweep dir a) := by
  cases dir
  · rfl
  · change T.outer (T.prev a.rev) = T.offer (T.spin a)
    unfold outer prev rimRay
    rw [Ray.rev_rev,third ha,rev_side]

theorem outer_before (ha : T.ok a) (dir : Bool) :
    T.viewOuter (!dir) a = T.viewOuter dir (T.sweep (!dir) a) := by
  cases dir
  · simp [viewOuter,sweep,prev_spin ha]
  · rfl

theorem view_left (ha : T.ok a) (axis : Col) (dir : Bool) :
    Star.leftOut (T.viewStar axis dir a) =
      dye (inv axis) (T.viewOuter dir a.rev) := by
  rw [Star.leftOut,← view_backward ha,view_was (ha.sweep _),viewTone_rev]
  have e := opposite_outer ha (!dir)
  rw [Bool.not_not] at e
  rw [e]

theorem view_right (ha : T.ok a) (axis : Col) (dir : Bool) :
    Star.rightOut (T.viewStar axis dir a) =
      dye (inv axis) (T.viewOuter (!dir) a.rev) := by
  rw [Star.rightOut,← view_shift ha,view_now (ha.sweep _),opposite_outer ha]

theorem host_view (T : Net F) (axis : Col) (dir : Bool) (a : Ray) :
    Sight.host (T.viewStar axis dir a) = T.viewEnd axis dir a := by
  rw [Sight.host,view_len,viewEnd]

def beforeEnd (T : Net F) (axis : Col) (dir : Bool) (a : Ray) :=
  T.viewEnd axis dir (T.sweep (!dir) a).rev
def afterEnd (T : Net F) (axis : Col) (dir : Bool) (a : Ray) :=
  T.viewEnd axis dir (T.sweep dir a).rev

theorem as_window (ha : T.ok a) (axis : Col) (dir : Bool) (e f : Tone)
    (l : T.val a=4 → 8 ≤ T.val a.rev →
      e = dye (inv axis) (T.viewOuter (!dir) a) ∧ f = dye (inv axis) (T.viewOuter dir a))
    (h : T.val a.rev=4 → 8 ≤ T.val a →
      e = dye (inv axis) (T.viewOuter dir a.rev) ∧ f = dye (inv axis) (T.viewOuter (!dir) a.rev)) :
    Sight.window (T.viewEnd axis dir a) (T.viewEnd axis dir a.rev)
      (T.beforeEnd axis dir a) (T.afterEnd axis dir a) (Star.was (T.viewStar axis dir a))
      (Star.now (T.viewStar axis dir a)) e f = T.edgeView axis dir a := by
  simp only [Sight.window,viewEnd_four,viewEnd_high ha.rev,viewEnd_high ha,view_was ha,view_now ha,
    edgeView,beforeEnd,afterEnd,shade,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,
    Bool.not_not]
  by_cases x : T.val a=4 ∧ 8 ≤ T.val a.rev
  · obtain ⟨rfl,rfl⟩ := l x.1 x.2
    simp only [ite_eq_left x,ite_eq_left (Or.inl x)]
  by_cases y : T.val a.rev=4 ∧ 8 ≤ T.val a
  · obtain ⟨rfl,rfl⟩ := h y.1 y.2
    simp only [ite_eq_right x,ite_eq_left y,ite_eq_left (Or.inr y)]
  simp only [ite_eq_right x,ite_eq_right y,ite_eq_right (not_or.mpr ⟨x,y⟩)]

theorem low_view (ha : T.ok a) (v : T.val a ≤ 6) (axis : Col) (dir : Bool) (e f : Tone)
    (l : T.val a=4 → 8 ≤ T.val a.rev →
      e = dye (inv axis) (T.viewOuter (!dir) a) ∧ f = dye (inv axis) (T.viewOuter dir a)) :
    lowFrame (T.viewStar axis dir a) (T.beforeEnd axis dir a)
      (T.viewEnd axis dir a.rev) (T.afterEnd axis dir a) e f = T.edgeView axis dir a := by
  rw [lowFrame,host_view]
  exact as_window ha axis dir _ _ l (by intro _;omega)

theorem high_view (ha : T.ok a) (v : 8 ≤ T.val a) (axis : Col) (dir : Bool) :
    highFrame (T.viewStar axis dir a) (T.beforeEnd axis dir a)
      (T.viewEnd axis dir a.rev) (T.afterEnd axis dir a) = T.edgeView axis dir a := by
  rw [highFrame,host_view]
  exact as_window ha axis dir _ _ (by omega) (fun _ _ => ⟨view_left ha _ _,view_right ha _ _⟩)

end


end Net
end Crown.Frame
