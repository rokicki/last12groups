import Crown.Journey
/-! Each indicated payment is present even before the checks for
closing up the walk. -/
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


variable {L : Bans} {B : Book}

structure Funded (T : Net F) (B : Book) : Prop where
  plain : ∀ a, T.ok a -> T.plain a -> B.sees (T.cornerData a)
  pair : ∀ a, T.ok a -> T.val a=4 -> B.supplies (T.directData a)
  rim : ∀ a, T.ok a -> T.Eligible a -> B.joins (T.reach a)

theorem paid (t : T.Best) (f : T.Avoids L)
    (m : ∀ a, T.ok a -> T.free a -> covered B (T.listAt L a)) : T.Funded B := by
  constructor
  · intro a ha p
    rw [<-(single_read ha p B L).1]
    exact pass_case (p:=fun e : Arc => e.cash.known B) (m a ha p.1) (plain_arc ha t f p)
  · intro a ha v
    have z : T.val (T.spin (T.prev a.rev)).rev=4 := by rw [spin_prev ha.rev,Ray.rev_rev,v]
    have y : T.free (T.prev a.rev) := by
      rw [free,prev_val ha.rev,corner_mark ha];exact ⟨no_two ha v,no_two ha.spin ((spin_val ha).trans v)⟩
    have h := pass_case (show (T.listAt L (T.prev a.rev)).all (fun e => e.cash.known B)
      from m _ ha.rev.prev y) (pair_arc ha.rev.prev t f y z)
    rw [pair_read ha.rev.prev z,spin_prev ha.rev,Ray.rev_rev] at h
    exact h
  · intro a ha p
    have h := pass_case (show (T.listAt L a).all (fun e => e.cash.known B)
      from m _ ha p.free) (rim_arc ha t f p)
    rw [rim_read ha p] at h
    exact h
end


end Net
end Crown.Frame
