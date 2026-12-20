import Crown.Six

/-! The four over the side from A to B faces B, A, the left rim
position of A, then the right rim position of B. -/
namespace Crown.Frame
open List Col
open Class12 (D Row Rows Paint par par_perm Integral Exact roll roll_perm
  Motion Rotates Rotations on_set injective_on map_extends nodup_cons_parts
  row_sub allperm par_point par_map par_xor par_agree)
variable {d : Job} {F : Frame d} {u : F.Names} {P Q : Rows} {r s : Row} {n : Int}

namespace One
open Net (hit)


def patternE (i : Col) (h : Bool) : Star :=
  [⟨same i,false⟩,⟨same (nextCol h i),false⟩,⟨zeroPair,false⟩,
    ⟨same (nextCol (!h) i),false⟩]

theorem findE {i : Col} {h : Bool} {w : Star} (x : w ∈ fourStars i h)
    (k : Star.now w=same i) : w=patternE i h := by
  obtain ⟨s,_,m⟩ := mem_flatMap.mp x
  obtain ⟨t,_,rfl⟩ := mem_map.mp m
  revert k
  cases i <;> cases h <;> cases s <;> cases t <;> decide +kernel
end One
end Crown.Frame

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


def e1 (T : Net F) (a : Ray) := T.spin (T.cap a)
def e2 (T : Net F) (a : Ray) := T.spin (T.e1 a)
def e3 (T : Net F) (a : Ray) := T.spin (T.e2 a)
def entryRay (T : Net F) (a : Ray) := T.rimRay (T.e2 a)
def patchKey (T : Net F) (a : Ray) := T.rimEdge (T.e2 a)

theorem ok.cap (ha : T.ok a) : T.ok (T.cap a) := ha.rev.side
theorem ok.e1 (ha : T.ok a) : T.ok (T.e1 a) := ha.cap.spin
theorem ok.e2 (ha : T.ok a) : T.ok (T.e2 a) := ha.e1.spin
theorem ok.e3 (ha : T.ok a) : T.ok (T.e3 a) := ha.e2.spin
theorem ok.entryRay (ha : T.ok a) : T.ok (T.entryRay a) := ha.e2.rim

theorem cap_triple (ha : T.ok a) : T.Triple (T.cap a) a.rev (T.prev a) :=
  (triple ha.rev).rotate.rotate
theorem e1_eq (ha : T.ok a) : T.e1 a=(T.prev a).rev := (cap_triple ha).side_rev
theorem e1_triple (ha : T.ok a) :
    T.Triple (T.e1 a) (T.prev (T.prev a)) (T.e2 a).rev := by
  rw [e2,e1_eq ha];exact triple ha.prev.rev

theorem e2_triple (ha : T.ok a) :
    T.Triple (T.e2 a) (T.entryRay a) (T.e3 a).rev := triple ha.e2

theorem Triple.cap_rev (g : T.Triple a b c) :
    (T.cap c).rev=T.spin (T.spin a) := by rw [cap,rev_side,g.side_rev]

theorem central.e3_back (k : T.central a) (ha : T.ok a) : T.spin (T.e3 a)=T.cap a :=
  around4 ha.cap (k.four ha)
theorem central.e2_val (k : T.central a) (ha : T.ok a) : T.val (T.e2 a)=4 := by
  rw [e2,spin_val ha.e1,e1,spin_val ha.cap,k.four ha]

theorem central.e3_val (k : T.central a) (ha : T.ok a) : T.val (T.e3 a)=4 := by
  rw [e3,spin_val ha.e2,k.e2_val ha]

theorem central.e3_triple (k : T.central a) (ha : T.ok a) :
    T.Triple (T.e3 a) (T.side (T.cap a).rev) (T.cap a).rev := by
  have j := triple ha.e3
  rw [show T.side (T.e3 a)=(T.cap a).rev from congrArg Ray.rev (k.e3_back ha)] at j
  exact j

theorem central.pattern (p : T.central a) (ha : T.ok a) :
    T.star (T.cap a) = patternE (T.base (T.cap a)) (T.cap a).2 :=
  findE (star_four ha.cap (p.four ha)) ((star_now ha.cap).trans (p.own ha))

theorem central.e2_zero (p : T.central a) (ha : T.ok a) :
    T.offer (T.e2 a)=zeroPair := by
  rw [<-star_now ha.e2,e2,spin_star ha.e1,e1,spin_star ha.cap,p.pattern ha];rfl

theorem central.e1_offer (p : T.central a) (ha : T.ok a) :
    T.offer (T.e1 a)=same (T.base (T.entryRay a)) := by
  rw [<-star_now ha.e1,e1,spin_star ha.cap,p.pattern ha,(e2_triple ha).color,
    e2,spin_base ha.e1,spin_snd,e1,spin_base ha.cap,spin_snd,Bool.not_not];rfl

theorem central.e3_offer (p : T.central a) (ha : T.ok a) :
    T.offer (T.e3 a)=same (T.base (T.e3 a).rev) := by
  rw [<-star_now ha.e3,e3,spin_star ha.e2,e2,spin_star ha.e1,e1,spin_star ha.cap,p.pattern ha,
    across,spin_snd,spin_snd,spin_snd,Bool.not_not,spin_base ha.cap.spin.spin,
    spin_base ha.cap.spin,spin_base ha.cap];rfl
end


end Net
end Crown.Frame
