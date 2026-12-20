import Crown.Words
/-! Moving the starting spoke in either direction. -/
namespace Crown.Frame
open List Col
open Class12 (D Row Rows Paint par par_perm Integral Exact roll roll_perm
  Motion Rotates Rotations on_set injective_on map_extends nodup_cons_parts
  row_sub allperm par_point par_map par_xor par_agree)
variable {d : Job} {F : Frame d} {u : F.Names} {P Q : Rows} {r s : Row} {n : Int}

variable {α β : Type} {l : List α}
def unroll (l : List α) := (roll l.reverse).reverse
theorem roll_rev (l : List α) : unroll (roll l) = l := by
  cases l <;> simp [unroll,roll]
theorem rev_roll (l : List α) : roll (unroll l) = l := by
  simpa [unroll] using congrArg List.reverse (roll_rev l.reverse)
@[simp] theorem unroll_map (l : List α) (f : α -> β) :
    unroll (l.map f) = (unroll l).map f := by
  rw [unroll,unroll,<-map_reverse,Class12.roll_map,map_reverse]
theorem unroll_perm (l : List α) : (unroll l).Perm l :=
  by
  have h := (roll_perm (unroll l)).symm
  rwa [rev_roll] at h
@[simp] theorem roll_len (l : List α) : (roll l).length=l.length := (roll_perm _).length_eq
@[simp] theorem unroll_len (l : List α) : (unroll l).length=l.length := (unroll_perm _).length_eq

abbrev head {α : Type} [Inhabited α] (l : List α) := l.headD default

def Star.now (l : Star) := (head l).tone
def Star.flag (l : Star) := (head l).mark
def Star.was (l : Star) := Star.now (unroll l)

end Crown.Frame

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

def prev (T : Net F) (a : Ray) := T.rimRay a.rev
theorem ok.prev (ha : T.ok a) : T.ok (T.prev a) := ha.rev.rim

theorem spin_prev (ha : T.ok a) : T.spin (T.prev a)=a :=
  (rim_spin ha.rev).trans (Ray.rev_rev a)

theorem prev_spin (ha : T.ok a) : T.prev (T.spin a)=a := third ha

theorem prev_home (ha : T.ok a) : T.home (T.prev a)=T.home a := by
  rw [<-spin_home ha.prev,spin_prev ha]

theorem prev_val (ha : T.ok a) : T.val (T.prev a)=T.val a := congrArg deg (prev_home ha)
theorem prev_base (ha : T.ok a) : T.base (T.prev a)=T.base a := same_origin ha.prev ha (prev_home ha)
theorem prev_snd (T : Net F) (a : Ray) : (T.prev a).2=(!a.2) := rim_snd T a.rev

theorem prev_ink (ha : T.ok a) : T.ink (T.prev a) = T.ink a.rev := rim_ink ha.rev
theorem prev_offer (ha : T.ok a) : T.offer (T.prev a)=T.offer a.rev :=
  (offer_side ha.rev.side).trans (offer_side ha.rev)

theorem spin_ring (ha : T.ok a) : T.ring (T.spin a) = roll (T.ring a) := by
  rw [<-closes ha,ring,spin_val ha,ring]
  generalize T.val a=n
  clear ha
  induction n generalizing a with
  | zero => rfl
  | succ n ih => rw [walk,walk.eq_2 T.spin a,map_cons,ih]

theorem prev_ring (ha : T.ok a) : T.ring (T.prev a) = unroll (T.ring a) := by
  rw [<-roll_rev (T.ring (T.prev a)),<-spin_ring ha.prev,spin_prev ha]

theorem spin_star (ha : T.ok a) : T.star (T.spin a) = roll (T.star a) := by
  rw [star,spin_ring ha,star,Class12.roll_map]

theorem prev_star (ha : T.ok a) : T.star (T.prev a) = unroll (T.star a) := by
  rw [star,prev_ring ha,star,unroll_map]

theorem head_star (ha : T.ok a) : head (T.star a) = T.dot a := ring_head ha _

theorem star_now (ha : T.ok a) : Star.now (T.star a) = T.offer a := by rw [Star.now,head_star ha];rfl
theorem star_flag (ha : T.ok a) : Star.flag (T.star a) = (T.val a.rev == 4) := by
  rw [Star.flag,head_star ha];rfl
theorem star_was (ha : T.ok a) : Star.was (T.star a) = T.offer a.rev := by
  rw [Star.was,<-prev_star ha,star_now ha.prev,prev_offer ha]
end


end Net
end Crown.Frame
