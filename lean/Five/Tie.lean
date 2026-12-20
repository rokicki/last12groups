import Five.Rounds

/-! Octahedral replacements, including the tie when the outside
corner opposite the spoke has degree at least eight. -/
namespace Crown.Frame.Sight
open List Col
variable {α : Type} {u v : Nat} {c : Col} {s t : Tone}

open Class12 (roll)


def tie (i j k : Col) (p u v w : Tone) (s : Int) (H D : Bool) :=
  let f := countPair u + countPair v + countPair w
  !trigger i j k p u v w || decide (s ≤ f) && (decide (s < f) || !D || H)

theorem hue_mate (i j : Col) (p : Ink) :
    mate (rot i j) (hue i p) = hue i (mate j p) := by
  cases i <;> cases j <;> cases p <;> rfl

theorem count_dye (i : Col) (p : Tone) : countPair (dye i p) = countPair p := by
  cases p with
  | one p => rfl
  | two a b => rw [countPair,dye,twin_pair];rfl

theorem tie_dye (i j k r : Col) (p u v w : Tone) (s : Int) (H D : Bool) :
    tie (rot r i) (rot r j) (rot r k) (dye r p) (dye r u) (dye r v) (dye r w) s H D =
      tie i j k p u v w s H D := by
  simp only [tie,count_dye,trigger]
  cases p with
  | one p =>
    rw [show dye r (.one p) = .one (hue r p) by rfl]
    simp only [Tone.first,hue_mate,dye_fixed,Tone.pair]
  | two a b => rw [show (dye r (.two a b)).pair = true from twin_pair _ _]; rfl

theorem tie_swap (i j k : Col) (p u v w : Tone) (s : Int) (H D : Bool) :
    tie i j k p u v w s H D = tie j i k p v u w s H D := by
  rw [tie,tie,Int.add_comm (countPair u)]
  simp only [trigger,Bool.and_left_comm,Bool.and_comm]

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


theorem Triple.bound (g : T.Triple a b c) (t : T.Best) :
    tie (T.base a) (T.base b) (T.base c) (T.offer a)
      (T.offer b.rev) (T.offer c.rev) (T.offer a.rev)
      (hit (T.val a) 6 + hit (T.val b) 6 + hit (T.val c) 6)
      (decide (10 ≤ T.val a) || decide (10 ≤ T.val b) || decide (10 ≤ T.val c))
      (decide (8 ≤ T.val (T.cap a))) := by
  rw [tie,Bool.or_eq_true]
  by_cases m : trigger (T.base a) (T.base b) (T.base c) (T.offer a)
      (T.offer b.rev) (T.offer c.rev) (T.offer a.rev)
  · obtain ⟨p,u,v⟩ := g.oct_test t m
    have q := g.plainB p
    have r := g.rotate.plainB q
    right
    rw [count_out g.middle q.1,count_out g.last r.1,count_out g.first p.1]
    simp only [Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_eq_eq_not,Bool.not_true,decide_eq_false_iff_not,
      decide_eq_true_eq]
    omega
  · exact Or.inl (by simp [m])

end


end Net
end Crown.Frame
