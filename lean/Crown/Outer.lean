import Crown.AcrossE
/-! The two rim positions meeting the outer plain triangle of A. -/
namespace Crown.Frame
open List Col
open Class12 (D Row Rows Paint par par_perm Integral Exact roll roll_perm
  Motion Rotates Rotations on_set injective_on map_extends nodup_cons_parts
  row_sub allperm par_point par_map par_xor par_agree)
variable {F : Frame .C1} {u : F.Names} {P Q : Rows} {r s : Row} {n : Int}

namespace Net
variable {T : Net F} {i j : D}
variable {a b c : Ray}

noncomputable section
open Classical

open Crown.Frame.One


theorem central.far (p : T.central a) (ha : T.ok a) : T.exposed (T.e3 a).rev := by
  refine ⟨no_two ha.e3 (p.e3_val ha),_,ha.e2.spin.rev,?_,?_⟩
  · rfl
  · rw [offer_across ha.e2,p.e2_zero ha]

theorem central.near (p : T.central a) (ha : T.ok a) : T.exposed (T.entryRay a) := by
  have g := e2_triple ha
  exact ⟨by rw [<-g.edge_val];exact no_two ha.e2 (p.e2_val ha),_,ha.entryRay,rfl,
    g.offer.trans (p.e2_zero ha)⟩

theorem rect_left (ha : T.ok a) (q : T.Rect a) :
    T.spin (T.e2 a).rev=T.leftRay a := by
  rw [(e1_triple ha).toward,<-q.fourth ha];rfl

theorem Triple.rect_right (g : T.Triple a b c) (k : T.central a) :
    T.spin (T.outerZero a).rev=(T.e3 c).rev := by
  have w := (g.rotate.rotate.center_turn.mp k).e3_triple g.last
  have z := w.spoke
  rw [g.cap_rev] at z
  exact z

theorem Triple.rect_exit (g : T.Triple a b c) :
    T.spin (T.e3 c).rev=(T.entryRay c).rev :=
  (e2_triple g.last).toward

theorem Rect.left_hidden (q : T.Rect a) (ha : T.ok a) :
    ¬T.exposed (T.leftRay a).rev := by
  rw [leftRay,rev_side]
  exact fun u => q.hidden ha (u.move ((ha.loc 4).symm))

theorem Rect.right_hidden (q : T.Rect a) (ha : T.ok a) :
    ¬T.exposed (T.outerZero a) :=
  fun u => q.hidden ha (u.move (outer_home ha).symm)

theorem inner.left (k : T.inner a) (ha : T.ok a) : T.exposed (T.leftRay a) :=
  (k.1.near ha).move (by
    rw [<-rect_left ha k.2,spin_home ha.e2.rev,(e2_triple ha).neighbor])

theorem Triple.exposed_right (g : T.Triple a b c) (k : T.inner a) : T.exposed (T.rightRay a) := by
  have u := (g.rotate.rotate.center_turn.mp k.1).far g.last
  apply u.move
  rw [<-g.rect_right k.1,spin_home g.first.outerZero.rev,(outer_triple g.first).neighbor]

theorem inner.right (k : T.inner a) (ha : T.ok a) : T.exposed (T.rightRay a) :=
  (triple ha).exposed_right k


theorem inner.left_view (k : T.inner a) (ha : T.ok a) :
    T.visitor (T.leftRay a) := by
  rw [visitor,<-show T.base (T.leftRay a).rev=nextCol (T.leftRay a).2 (T.base (T.leftRay a))
      from T.across _]
  exact Bool.or_eq_true_iff.mpr (Or.inr (k.2.shift ha ha.leftRay.rev (by
    rw [leftRay,rev_side];exact ha.loc 4)).1)

theorem inner.right_view (k : T.inner a) (ha : T.ok a) :
    T.visitor (T.outerZero a).rev := by
  rw [visitor,<-show T.base (T.outerZero a).rev.rev=nextCol (T.outerZero a).rev.2 (T.base (T.outerZero a).rev)
      from T.across _,Ray.rev_rev]
  exact Bool.or_eq_true_iff.mpr (Or.inr (k.2.shift ha ha.outerZero (outer_home ha)).1)
end


end Net
end Crown.Frame
