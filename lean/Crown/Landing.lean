import Crown.SumRules
/-! No outer zero of a selected rectangle is a central face or
the outer zero of a different selected rectangle. -/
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


def retreat (T : Net F) (a : Ray) := T.prev (T.prev (T.prev a))
def landing (T : Net F) (a : Ray) := T.inner (T.retreat a)
def outerCredit (T : Net F) (B : Book) (a : Ray) :=
  if T.landing a then T.credit B a else 0

theorem ok.retreat (ha : T.ok a) : T.ok (T.retreat a) := ha.prev.prev.prev

theorem retreat_outer (ha : T.ok a) : T.retreat (T.outerZero a)=a := by
  rw [retreat,outerZero,prev_spin ha.spin.spin,prev_spin ha.spin,prev_spin ha]
theorem outer_retreat (ha : T.ok a) : T.outerZero (T.retreat a)=a := by
  rw [retreat,outerZero,spin_prev ha.prev.prev,spin_prev ha.prev,spin_prev ha]

theorem landing.blocked (u : T.landing a) (ha : T.ok a) : ¬T.exposed a := by
  have h : T.Rect (T.retreat a) := u.2
  have k := h.right_hidden ha.retreat
  rwa [outer_retreat ha] at k

theorem Triple.other_exposed (g : T.Triple a b c) (u : T.landing a) :
    T.exposed b ∧ T.exposed c := by
  have k : T.inner (T.retreat a) := u
  have x := k.right g.first.retreat
  have y := k.left g.first.retreat
  rw [rightRay,outer_retreat g.first,g.rim] at x
  rw [leftRay,outer_retreat g.first,g.2.1] at y
  exact ⟨x,y⟩

theorem Triple.other_plain (g : T.Triple a b c) (u : T.landing a) (r : recognizers) :
    ¬T.central a := by
  obtain ⟨x,y⟩ := g.other_exposed u
  have i := x.no_rect g.middle
  have j := y.no_rect g.last
  intro k
  rcases g.hot_cases k r with ⟨_,q,_⟩|⟨_,q,_⟩|⟨_,_,q⟩|⟨_,q,_⟩
  · exact i q
  · exact i q
  · exact j q
  · exact i q

variable {B : Book} {E : Ends}

theorem credit_turn (g : T.Triple a b c) (B : Book) :
    T.credit B b=T.credit B a := by
  have y : T.plain b ↔ T.plain a :=
    ⟨fun p => g.rotate.rotate.plainB (g.rotate.plainB p),g.plainB⟩
  rw [credit,credit,propext y]
  exact congrArg (fun x => if T.plain a then x else (0:Int)) (g.byFace_next (T.qFee B))

theorem Triple.claimed (g : T.Triple a b c) (u : T.landing a) (B : Book) :
    T.byFace (T.outerCredit B) a=T.credit B a := by
  obtain ⟨x,y⟩ := g.other_exposed u
  have i : ¬T.landing b := fun k => k.blocked g.middle x
  have j : ¬T.landing c := fun k => k.blocked g.last y
  simp only [byFace,g.rim,g.2.1,outerCredit,ite_eq_left u,ite_eq_right i,ite_eq_right j,
    Int.add_zero]

def faceFee (T : Net F) (B : Book) (a : Ray) := if T.plain a then T.qFee B a else 0
def centerFee (T : Net F) (B : Book) (a : Ray) := if T.central a then T.qFee B a else 0

theorem Triple.face_total (g : T.Triple a b c) (B : Book) :
    T.byFace (T.faceFee B) a=T.credit B a := by
  have x : T.plain b ↔ T.plain a :=
    ⟨fun p => g.rotate.rotate.plainB (g.rotate.plainB p),g.plainB⟩
  have y : T.plain c ↔ T.plain a :=
    ⟨g.rotate.rotate.plainB,fun p => g.rotate.plainB (g.plainB p)⟩
  simp only [byFace,faceFee,credit,faceSum,g.rim,g.2.1,x,y]
  split <;> simp

theorem Triple.center_total (g : T.Triple a b c) (B : Book) :
    T.byFace (T.centerFee B) a=(if T.central a then T.credit B a else 0) := by
  simp only [byFace,centerFee,g.rim,g.2.1,g.center_turn,g.rotate.rotate.center_turn.symm]
  split
  next h => rw [credit,ite_eq_left h.1,faceSum,g.rim,g.2.1]
  · rfl
end


end Net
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

variable {B : Book} {E : Ends}
theorem Triple.charge_face (g : T.Triple a b c) (h : T.Receipts B E) :
    T.byFace (T.centerFee B) a + T.byFace (T.outerCredit B) a ≤ T.byFace (T.faceFee B) a := by
  rw [g.center_total,g.face_total]
  by_cases u : T.landing a
  · rw [ite_eq_right (g.other_plain u h.rect),g.claimed u,Int.zero_add]
    exact Int.le_refl _
  by_cases v : T.landing b
  · have r := mt g.center_turn.mpr (g.rotate.other_plain v h.rect)
    rw [ite_eq_right r,<-g.byFace_next,g.rotate.claimed v,credit_turn g,Int.zero_add]
    exact Int.le_refl _
  by_cases w : T.landing c
  · have r := mt g.rotate.rotate.center_turn.mp (g.rotate.rotate.other_plain w h.rect)
    rw [ite_eq_right r,g.rotate.rotate.byFace_next,g.rotate.rotate.claimed w,
      <-credit_turn g.rotate.rotate,Int.zero_add]
    exact Int.le_refl _
  simp only [byFace,g.rim,g.2.1,outerCredit,ite_eq_right u,ite_eq_right v,ite_eq_right w,
    Int.add_zero]
  split
  · exact Int.le_refl _
  next k => exact h.ordinary g.first k

theorem Receipts.plain_total (h : T.Receipts B E) :
    T.total (T.centerFee B) + T.total (T.outerCredit B) ≤ T.total (T.faceFee B) := by
  have k := total_le (T:=T) (w:=fun a => T.byFace (T.centerFee B) a + T.byFace (T.outerCredit B) a)
    (v:=T.byFace (T.faceFee B)) (fun _ ha => (triple ha).charge_face h)
  rw [total_add,total_face,total_face,total_face] at k;omega

def outerPart (T : Net F) (B : Book) (a : Ray) :=
  if T.inner a then T.credit B (T.outerZero a) else 0

theorem total_outer (T : Net F) (w : Ray -> Int) :
    T.total (fun a => w (T.outerZero a)) = T.total w :=
  (T.total_spin (fun a => w (T.spin (T.spin a)))).trans (T.total_twice w)

theorem outer_account (T : Net F) (B : Book) :
    T.total (T.outerPart B) = T.total (T.outerCredit B) := by
  rw [<-T.total_outer (T.outerCredit B)]
  exact total_eq (fun a ha => by rw [outerCredit,landing,retreat_outer ha];rfl)
end


end Net
end Crown.Frame
