import Crown.Spend
/-! From actual geometry to a particular payment arc. -/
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

def point (T : Net F) (a : Ray) := sourceCode (T.base a) a.2 (T.offer a.rev) (T.offer a) (T.guest a.rev)
def motion (T : Net F) (a : Ray) := (T.atom a).weight .C1 (T.base a) - signed a.2 1

def singleArc (T : Net F) (L : Bans) (a : Ray) :=
  (T.gate L a).flat (T.gate L (T.spin a)) (T.guest a.rev) (T.guest (T.spin a).rev)

def pairArc (T : Net F) (L : Bans) (a : Ray) :=
  (T.gate L a).direct (T.gate L (T.spin a)) (T.gate L (T.spin (T.spin a)))
    (T.guest a.rev) (T.guest (T.spin a).rev) (T.guest (T.spin (T.spin a)).rev)

def rimArc (T : Net F) (L : Bans) (a : Ray) :=
  (T.gate L a).patch (T.gate L (T.spin a)) (T.gate L (T.spin (T.spin a)))
    (T.gate L (T.spin (T.spin (T.spin a)))) (T.guest a.rev)
    (T.guest (T.spin (T.spin (T.spin a))).rev)

theorem state_gate (ha : T.ok a) (L : Bans) :
    (T.gate L a).state (T.guest a.rev)=T.point a := by rw [Gate.state,gate_s ha];rfl

theorem jump_gate (ha : T.ok a) (L : Bans) : (T.gate L a).jump=T.motion a := by
  rw [Gate.jump,gate_s ha];rfl

theorem mark_gate (ha : T.ok a) (L : Bans) :
    (T.gate L a).s.mark ↔ T.val a.rev=4 := by simp [gate_s ha]

theorem plain_arc (ha : T.ok a) (t : T.Best) (f : T.Avoids L) (p : T.plain a) :
    T.singleArc L a ∈ T.listAt L a :=
  pass_plain (gate_pass ha t f) (mt (mark_gate ha L).mp p.1.2) (mt (mark_gate ha.spin L).mp p.2)

theorem pair_arc (ha : T.ok a) (t : T.Best) (f : T.Avoids L)
    (k : T.free a) (v : T.val (T.spin a).rev=4) :
    T.pairArc L a ∈ T.listAt L a :=
  pass_pair (gate_pass ha t f) (gate_pass ha.spin t f)
    (mt (mark_gate ha L).mp k.2) ((mark_gate ha.spin L).mpr v)

theorem rim_arc (ha : T.ok a) (t : T.Best) (f : T.Avoids L) (k : T.Eligible a) :
    T.rimArc L a ∈ T.listAt L a := by
  refine pass_rim (gate_pass ha t f) (gate_pass ha.spin t f) (gate_pass ha.spin.spin t f) ?_ ?_ ?_
  · simp only [Gate.rim,gate_s ha,gate_s ha.spin,gate_s ha.spin.spin,gate_s ha.spin.spin.spin]
    exact k.form
  · rw [Gate.rect,gate_s ha.spin];exact k.first
  · rw [Gate.rect,gate_s ha.spin.spin];exact k.second

theorem single_read (ha : T.ok a) (p : T.plain a) (B : Book) (L : Bans) :
    (T.singleArc L a).cash.known B = B.sees (T.cornerData a) ∧
    (T.singleArc L a).cash.pay B = T.qFee B a := by
  simp only [singleArc,Gate.flat,Gate.corner,gate_own,gate_s ha,gate_s ha.spin,offer_plain p,
    Tone.first,Request.known,Request.pay]
  have w := (triple ha).purchase B
  rw [rev_side] at w
  dsimp only [qID,qFee] at w ⊢
  exact w

theorem pair_read (ha : T.ok a) (v : T.val (T.spin a).rev=4) (L : Bans) :
    (T.pairArc L a).cash = .pair (T.directData (T.spin a).rev) := by
  simp only [pairArc,Gate.direct,gate_s ha,gate_s ha.spin.spin,gate_own,pair_view ha v]

theorem rim_read (ha : T.ok a) (k : T.Eligible a) (L : Bans) :
    (T.rimArc L a).cash = .rim (T.reach a) := by
  have z := corner_mark ha.spin.spin.spin.rev
  rw [Ray.rev_rev,prev_spin ha.spin.spin] at z
  have w : (T.val (T.spin (T.spin a)).rev==4) = (!(T.val (T.spin a).rev==4)) := by
    have u := k.form
    simp only [shape,Bool.and_eq_true,bne_iff_ne] at u
    exact Bool.eq_not_of_ne (Ne.symm u.1.1.1.2)
  simp only [rimArc,Gate.patch,tripleKey,gate_s ha,gate_s ha.spin,gate_s ha.spin.spin.spin,gate_own,
    reach,link,<-z,w,Ray.rev_rev,Ray.rev_snd,across,spin_base ha.spin.spin,spin_base ha.spin,
    spin_base ha,spin_snd,Bool.not_not,nextCol]
end


end Net
end Crown.Frame
