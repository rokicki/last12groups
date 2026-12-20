import Crown.Recolor
/-! No two fours are adjacent. -/
namespace Crown.Frame
open List Col
open Class12 (D Row Rows Paint par par_perm Integral Exact roll roll_perm
  Motion Rotates Rotations on_set injective_on map_extends nodup_cons_parts
  row_sub allperm par_point par_map par_xor par_agree)
variable {d : Job} {F : Frame d} {u : F.Names} {P Q : Rows} {r s : Row} {n : Int}

namespace Net
variable {T : Net F} {i j : D}
variable {a b c : Ray}

theorem other_end (ha : T.ok a) (hb : T.ok b) (u : T.home a = T.home b)
    (e : a ≠ b) : T.home a.rev ≠ T.home b.rev :=
  fun k => e (determined ha hb u k)

theorem diagonal (ha : T.ok a) : T.home (T.spin (T.spin a)).rev ≠ T.home a.rev :=
  other_end ha.spin.spin ha ((spin_home ha.spin).trans (spin_home ha)) ha.again

theorem further (ha : T.ok a) : T.home (T.side (T.spin (T.spin a))) ≠ T.home a.rev := by
  apply other_end ha.spin.spin.spin ha ((spin_home ha.spin.spin).trans
    ((spin_home ha.spin).trans (spin_home ha)))
  intro h
  have t := congrArg Prod.snd h
  rw [spin_snd,spin_snd,spin_snd] at t
  revert t
  cases a.2 <;> decide

theorem distinct_base (ha : T.ok a) : T.home a ≠ T.home a.rev :=
  fun h => T.base_ne a (same_origin ha ha.rev h)

theorem no_two (ha : T.ok a) (v : T.val a = 4) : T.val a.rev ≠ 4 := by
  intro w
  let S := single ha ((can_iff ha).mpr ⟨v,two_small ha v w⟩)
  have k : T.ok a.rev := ha.rev
  let b := T.spin (T.spin a.rev)
  have p : ¬ S.onRay b := by
    change T.home b ≠ T.home a
    rw [show T.home b = T.home a.rev from (spin_home k.spin).trans (spin_home k)]
    exact (distinct_base ha).symm
  have q : ¬ S.onRay b.rev := by
    have t := diagonal k
    rw [Ray.rev_rev] at t
    exact t
  have l : ¬ S.onRay (T.side b) := by
    have t := further k
    rw [Ray.rev_rev] at t
    exact t
  have old : T.ink b = mate (T.base a.rev) (T.ink a.rev) := opposite k w
  have fresh : S.recolor.ink b = mate (T.base a.rev) (S.recolor.ink a.rev) :=
    opposite (T:=S.recolor) (a:=a.rev) k w
  have c := S.labeled_rev k (by rw [Ray.rev_rev]; exact (rfl : T.home a = T.home a))
  rw [S.new_ink,S.new_ink,S.keep p q l,old,c,Ray.rev_rev] at fresh
  exact mate_diff (T.base a) (T.ink a.rev) (mate_inj fresh.symm)

theorem one_small (ha : T.ok a) (v : T.val a = 4) :
    T.val (T.side a) ≠ 4 := no_two ha.spin ((spin_val ha).trans v)

def independent (T : Net F) (ch : Row -> Prop) (k : ∀ r ∈ T.Z, ch r -> T.Can r) :
    Pick T where
  which := ch
  can := k
  apart _a h p q := no_two h (k _ h.here.1 p).1 (k _ h.rev.here.1 q).1

end Net
end Crown.Frame
