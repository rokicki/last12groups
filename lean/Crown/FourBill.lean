import Crown.Window

/-! Geometric receipt bounds at a four. -/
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


def rimEdge (T : Net F) (f : Ray) :=
  (T.place f).rimKey (T.piece f) (T.piece (T.spin f))
def beginAt (T : Net F) (f : Ray) :=
  (T.place f).beginAt (T.piece (T.spin (T.spin f))) (T.piece (T.prev f))
def finishAt (T : Net F) (f : Ray) :=
  (T.place f).finishAt (T.piece (T.spin (T.spin f))) (T.piece (T.prev f))
def fourSum (T : Net F) (B : Book) (f : Ray) :=
  T.dFee B f + T.dFee B (T.spin f) + T.dFee B (T.spin (T.spin f)) + T.dFee B (T.prev f)

attribute [local irreducible] One.bill Book.supplies Book.direct Place.next
  fourTest SideOK
theorem four_bill {B : Book} {E : Ends} (ha : T.ok a) (v : T.val a=4) (t : T.Best)
    (h : allFours B E)
    (w : ∀ f, T.ok f -> T.val f=4 -> B.supplies (T.directData f)) :
    2*scale ≤ T.fourSum B a ∧
    (T.beginAt a -> E.start (T.rimEdge a) ≤ T.dFee B (T.spin (T.spin a)) + T.dFee B (T.spin a)) ∧
    (T.finishAt a -> E.stop (T.rimEdge a) ≤ T.dFee B (T.prev a) + T.dFee B a) := by
  have b := (spin_val ha).trans v
  have c := (spin_val ha.spin).trans b
  have d := (spin_val ha.spin.spin).trans c
  have r := window ha v t
  have s := window ha.spin b t
  have j := window ha.spin.spin c t
  have k := window ha.spin.spin.spin d t
  have l := w _ ha v
  have m := w _ ha.spin b
  have n := w _ ha.spin.spin c
  have o := w _ ha.spin.spin.spin d
  simp only [fourSum,dFee,beginAt,finishAt,rimEdge,directData,place_spin ha.spin.spin,
    place_spin ha.spin,place_spin ha,around4 ha v,prev_spin ha.spin.spin,
    prev_spin ha.spin,prev_spin ha,prev4 ha v] at s j k l m n o ⊢
  exact interpret_four (run_four h (p:=T.place a) (star_four ha v) r s j k) l m n o
end


end Net
end Crown.Frame
