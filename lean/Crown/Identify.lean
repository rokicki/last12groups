import Crown.Budgets
/-! Identifying the rectangular star by the price key of a central
corner. Only the six-star case is needed. -/
namespace Crown.Frame
open List Col
open Class12 (D Row Rows Paint par par_perm Integral Exact roll roll_perm
  Motion Rotates Rotations on_set injective_on map_extends nodup_cons_parts
  row_sub allperm par_point par_map par_xor par_agree)
variable {d : Job} {F : Frame d} {u : F.Names} {P Q : Rows} {r s : Row} {n : Int}

namespace One
open Net (hit)


def recognizes (i : Col) (h : Bool) (w : Star) :=
  !(Star.now w == .one .o && Star.was w == same (nextCol (!h) i) &&
    Star.now (roll w) == same (nextCol h i) &&
    cornerID i h (host i w) == rectangleID) || w == rectangle i h

def recognizers :=
  colors.all fun i => signs.all fun h =>
    (shortStars .C1 i h 6).all (recognizes i h)

theorem identify {i : Col} {h : Bool} {w : Star} (t : recognizers)
    (k : w ∈ shortStars .C1 i h 6)
    (a : Star.now w=.one .o) (b : Star.was w=same (nextCol (!h) i))
    (c : Star.now (roll w)=same (nextCol h i))
    (e : cornerID i h (host i w)=rectangleID) : w=rectangle i h := by
  simp only [recognizers,all_eq_true] at t
  have m := t i (in_colors _) h (in_signs _) w k
  simpa [recognizes,a,b,c,e] using m

theorem rect_length (i : Col) (h : Bool) : (rectangle i h).length=6 := rfl
theorem zero_other (i : Col) : zeroPair ≠ same i := by cases i <;> decide

end One
end Crown.Frame
