import Crown.OctDelta

/-! A necessary degree condition at every flippable octahedron, common
to both classes. The second assertion uses the tie break at six. -/
namespace Crown.Frame
open List Col
open Class12 (D Row Rows Paint par par_perm Integral Exact roll roll_perm
  Motion Rotates Rotations on_set injective_on map_extends nodup_cons_parts
  row_sub allperm par_point par_map par_xor par_agree)
variable {d : Job} {F : Frame d} {u : F.Names} {P Q : Rows} {r s : Row} {n : Int}

namespace Net
variable {T : Net F} {i j : D}
variable {a b c : Ray}

open Tile Loop
variable {I J : List Tile} {t : Tile}

variable {L M N : Loop} {f : Account} {R W : List Port} {A B C : Port} {e j₀ : Ray} {l : Ink} {h : Bool}

def Rule (a b c i j k : Nat) :=
  let s := hit a 6 + hit b 6 + hit c 6
  let f := hit i 4 + hit j 4 + hit k 4
  s ≤ f ∧ (s=f -> (8 ≤ i ∨ 8 ≤ j ∨ 8 ≤ k) -> 10 ≤ a ∨ 10 ≤ b ∨ 10 ≤ c)

theorem arithmetic {a b c i j k : Nat}
    (p : 3 ≤ a) (q : 3 ≤ b) (r : 3 ≤ c) (l : 2 ≤ i) (m : 2 ≤ j) (n : 2 ≤ k)
    (t : ¬ (0 <
      (down 4 (2*a) + down 4 (2*b) + down 4 (2*c)) +
      (up 4 (2*i) + up 4 (2*j) + up 4 (2*k)) ∨
      0 = (down 4 (2*a) + down 4 (2*b) + down 4 (2*c)) +
      (up 4 (2*i) + up 4 (2*j) + up 4 (2*k)) ∧
      0 < (down 6 (2*a) + down 6 (2*b) + down 6 (2*c)) +
      (up 6 (2*i) + up 6 (2*j) + up 6 (2*k)))) : Rule (2*a) (2*b) (2*c) (2*i) (2*j) (2*k) := by
  rw [four_down p,four_down q,four_down r,four_up l,four_up m,four_up n] at t
  refine ⟨by omega,?_⟩
  intro eq big
  apply Classical.byContradiction
  intro z
  have w := t
  rw [six_down p (by omega),six_down q (by omega),six_down r (by omega),
      six_up l,six_up m,six_up n] at w
  split at w <;> split at w <;> split at w <;> omega

end Net
end Crown.Frame
