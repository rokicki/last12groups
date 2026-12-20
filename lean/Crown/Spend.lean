import Crown.Pass
/-! Ordinary transfers plus the positive part of the change to a
rim payment. The two end spokes of a possible triple are distinguished
from its two internal spokes by the presence of a repeated zero. -/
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


def ordinary (T : Net F) (B : Book) (a : Ray) : Int :=
  if T.free a then
    if T.val (T.spin a).rev=4 then T.dFee B (T.spin a).rev else T.qFee B a
  else 0

def exposed (T : Net F) (a : Ray) :=
  T.val a≠4 ∧ ∃ b, T.ok b ∧ T.home b=T.home a ∧ T.offer b=zeroPair

def border (T : Net F) (a : Ray) := T.exposed a.rev

def link (T : Net F) (a : Ray) :=
  linkCode (T.base a) a.2 (T.offer a.rev) (T.val (T.spin a).rev==4) (T.guest a.rev) (T.guest a)

def reach (T : Net F) (a : Ray) :=
  (T.link a,T.link (T.spin (T.spin (T.spin a))).rev)

def visitor (T : Net F) (a : Ray) :=
  T.val a.rev==4 || looksRect (nextCol a.2 (T.base a)) (T.guest a.rev)

def shape (T : Net F) (a : Ray) :=
  let b := T.spin a
  let c := T.spin b
  let d := T.spin c
  T.val a.rev != 4 && T.val d.rev != 4 && (T.val b.rev==4) != (T.val c.rev==4) &&
    T.offer a == (if T.val b.rev==4 then zeroPair else Tone.one .o) &&
    T.offer b == same (T.base a) &&
    T.offer c == (if T.val c.rev==4 then zeroPair else Tone.one .o)

structure Eligible (T : Net F) (a : Ray) : Prop where
  free : T.free a
  left : T.border a
  mid : ¬T.border (T.spin a)
  mid' : ¬T.border (T.spin (T.spin a))
  right : T.border (T.spin (T.spin (T.spin a)))
  form : T.shape a
  first : T.visitor (T.spin a)
  second : T.visitor (T.spin (T.spin a))

def threeFees (T : Net F) (B : Book) (a : Ray) :=
  T.ordinary B a + T.ordinary B (T.spin a) + T.ordinary B (T.spin (T.spin a))
def merged (T : Net F) (B : Book) (a : Ray) :=
  T.Eligible a ∧ T.threeFees B a < B.extra (T.reach a)

def bonus (T : Net F) (B : Book) (a : Ray) :=
  if T.merged B a then B.extra (T.reach a) - T.threeFees B a else 0
def spend (T : Net F) (B : Book) (a : Ray) := T.ordinary B a + T.bonus B a

def startAt (T : Net F) (B : Book) (a : Ray) :=
  T.free a ∧ ¬T.merged B (T.prev a) ∧ ¬T.merged B (T.prev (T.prev a))

variable {B : Book}

theorem bonus_pos (T : Net F) (B : Book) (a : Ray) : 0 ≤ T.bonus B a := by
  rw [bonus];split
  next h => have := h.2;omega
  · exact Int.le_refl _

theorem bonus_bound (k : T.Eligible a) (B : Book) :
    B.extra (T.reach a) ≤ T.threeFees B a + T.bonus B a := by
  rw [bonus,merged,and_iff_right k];split <;> omega

theorem merged.start (ha : T.ok a) (k : T.merged B a) : T.startAt B a := by
  refine ⟨k.1.free,fun q => q.1.mid ?_,fun q => q.1.mid' ?_⟩
  · rw [spin_prev ha];exact k.1.left
  · rw [spin_prev ha.prev,spin_prev ha];exact k.1.left

theorem merged.next (k : T.merged B a) : ¬T.merged B (T.spin a) :=
  fun q => k.1.mid q.1.left

theorem merged.next2 (k : T.merged B a) : ¬T.merged B (T.spin (T.spin a)) :=
  fun q => k.1.mid' q.1.left

theorem spend_free (m : ¬T.free a) (B : Book) : T.spend B a=0 := by
  have q : ¬T.merged B a := fun u => m u.1.free
  simp [spend,bonus,ordinary,m,q]

theorem nonfour_next (ha : T.ok a) (v : T.val a.rev=4) :
    T.free (T.spin a) := by
  refine ⟨?_,fun k => one_small ha.side k ((congrArg deg (next_vertex ha)).trans v)⟩
  rw [spin_val ha]
  have w := no_two ha.rev v
  rwa [Ray.rev_rev] at w

theorem start_exists (ha : T.ok a) (v : T.val a≠4) (B : Book) :
    ∃ b, T.ok b ∧ T.home b=T.home a ∧ T.startAt B b := by
  suffices ∃ b, T.ok b ∧ T.home b=T.home a ∧ T.free b by
    obtain ⟨b,hb,y,p⟩ := this
    by_cases u : T.merged B (T.prev b)
    · exact ⟨_,hb.prev,(prev_home hb).trans y,u.start hb.prev⟩
    by_cases w : T.merged B (T.prev (T.prev b))
    · exact ⟨_,hb.prev.prev,(prev_home hb.prev).trans ((prev_home hb).trans y),w.start hb.prev.prev⟩
    exact ⟨_,hb,y,p,u,w⟩
  by_cases w : T.val a.rev=4
  · exact ⟨_,ha.spin,spin_home ha,nonfour_next ha w⟩
  exact ⟨_,ha,rfl,v,w⟩
end


end Net
end Crown.Frame
