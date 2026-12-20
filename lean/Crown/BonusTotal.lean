import Crown.FourTotal
/-! The two injections to rim sectors have disjoint images, since
only the first kind has a marked second spoke. -/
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


theorem total_entry (T : Net F) (w : Ray -> Int) :
    T.total (fun a => w (T.entryRay a))=T.total w :=
  (T.total_cap (fun a => w (T.rimRay (T.spin (T.spin a))))).trans
    ((T.total_twice (fun a => w (T.rimRay a))).trans (T.total_rim w))

theorem total_right (T : Net F) (w : Ray -> Int) :
    T.total (fun a => w (T.rightRay a))=T.total w :=
  (T.total_outer (fun a => w (T.rimRay a))).trans (T.total_rim w)

def leftBonus (T : Net F) (B : Book) (a : Ray) :=
  if T.val (T.spin a).rev=4 then T.bonus B a else 0
def rightBonus (T : Net F) (B : Book) (a : Ray) :=
  if T.val (T.spin a).rev=4 then 0 else T.bonus B a

theorem bonus_total (T : Net F) (B : Book) :
    T.total (T.leftBonus B)+T.total (T.rightBonus B)=T.total (T.bonus B) := by
  rw [<-total_add]
  apply total_eq
  intro a _
  simp only [leftBonus,rightBonus];split <;> omega

theorem extension_total (T : Net F) (B : Book) :
    T.total (T.extension B) ≤ T.total (T.outerCredit B) + T.total (T.bonus B) := by
  rw [<-outer_account,<-bonus_total,<-total_entry T (T.leftBonus B),
    <-total_right T (T.rightBonus B),<-total_add,<-total_add]
  apply total_le
  intro a ha
  by_cases k : T.inner a
  · have x := (k.2.plain_outer ha).1.1
    simp only [extension,outerPart,ite_eq_left k,leftBonus,rightBonus,
      (e2_triple ha).spoke,(outer_triple ha).spoke,Ray.rev_rev,k.1.e2_val ha,
      ↓reduceIte,ite_eq_right x]
    omega
  simp only [extension,outerPart,ite_eq_right k,leftBonus,rightBonus]
  have x := T.bonus_pos B (T.entryRay a)
  have y := T.bonus_pos B (T.rightRay a)
  split <;> split <;> omega
end


end Net
end Crown.Frame
