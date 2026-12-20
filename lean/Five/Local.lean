import Five.Relative
/-! The three local constraints before symmetry reduction. The disk
tests use the star at the actual spoke and its reverse. -/
namespace Crown.Frame.Sight
open List Col
variable {α : Type} {u v : Nat} {c : Col} {s t : Tone}

open Class12 (roll)

open Net (hit)
def clearSide (B : Bans) (i : Col) (h : Bool) (w u : Star) : Bool :=
  u.isEmpty || !B.contains (.edge i h w u)

def clearRim (B : Bans) (i : Col) (h : Bool) (w u v : Star) : Bool :=
  u.isEmpty || v.isEmpty ||
    (!B.contains (.edge (nextCol h i) h (unroll u) (roll v)) &&
     !B.contains (.edge (nextCol (!h) i) (!h) (roll v) (unroll u)) &&
     !B.contains (.face i h w (unroll u) v))

def checkPair (B : Bans) (i : Col) (h : Bool) (w u v : Star) : Bool :=
  compatible i h (Net.hit w.length 6) (Star.was w) (Star.now w) (Star.rightOut w) u v &&
  clearRim B i h w u v

def rawOut (i : Col) (w u v : Star) : List Tone :=
  if u.isEmpty && v.isEmpty then (palette i).filter (apart (Star.now w))
  else [exterior u v]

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

theorem edge_ban (g : T.Avoids B) (ha : T.ok a) :
    (B.contains (.edge (T.base a) a.2 (T.star a) (T.star a.rev))) = false := by
  exact Bool.eq_false_iff.mpr (g.edge _ ha)

theorem side_clear (g : T.Avoids B) (ha : T.ok a) :
    clearSide B (T.base a) a.2 (T.star a) (T.thin a.rev) := by
  unfold clearSide
  by_cases t : (T.thin a.rev).isEmpty
  · simp [t]
  · rw [thin_eq t,edge_ban g ha];simp

theorem rim_clear (g : T.Avoids B) (ha : T.ok a) :
    clearRim B (T.base a) a.2 (T.star a) (T.thin a.rev) (T.thin (T.spin a).rev) := by
  have t : T.Triple a (T.rimRay a) (T.side a) := triple ha
  have w := edge_ban g t.middle
  have v := edge_ban g t.middle.rev
  have f : B.contains (.face (T.base a) a.2 (T.star a) (T.star (T.rimRay a)) (T.star (T.side a))) =
      false := Bool.eq_false_iff.mpr (g.face _ _ _ t)
  have j : T.base (T.rimRay a) = nextCol a.2 (T.base a) := (corner ha).trans (T.across a)
  have k : T.base (T.rimRay a).rev = nextCol (!a.2) (T.base a) := by
    rw [across,j,show (T.rimRay a).2 = a.2 from rim_snd _ _]
    exact next_next a.2 (T.base a)
  rw [j,rim_snd] at w
  rw [k,Ray.rev_rev,Ray.rev_snd,rim_snd] at v
  unfold clearRim
  by_cases h : (T.thin a.rev).isEmpty
  · simp [h]
  by_cases l : (T.thin (T.spin a).rev).isEmpty
  · simp [l]
  rw [thin_eq h,thin_eq l,← prev_star ha.rev,t.before,
    show (T.spin a).rev = T.side a from rfl,← spin_star ha.side,t.toward,w,v,f]
  simp

theorem pair_pass (t : T.Best) (g : T.Avoids B) (ha : T.ok a) :
    checkPair B (T.base a) a.2 (T.star a) (T.thin a.rev) (T.thin (T.spin a).rev) := by
  rw [checkPair,rim_clear g ha,Bool.and_true,star_len,star_now ha,star_was ha,Star.rightOut,
    ← spin_star ha,star_now ha.spin]
  exact local_step ha t

theorem raw_outer (ha : T.ok a) (v : T.val a = 4) :
    T.outer a ∈ rawOut (T.base a) (T.star a) (T.thin a.rev) (T.thin (T.spin a).rev) := by
  rw [rawOut,star_now ha]
  split
  · exact four_outer ha v
  next k =>
    have t : T.Triple a (T.rimRay a) (T.spin a).rev := triple ha
    exact mem_singleton.mpr (t.known_outer k).symm

end


end Net
end Crown.Frame
