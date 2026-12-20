import Crown.OctSix
/-! Exact gain in each degree count at the six vertices. -/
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

variable {U V X Y Z : Row} {D₀ : Rows}

def down (k m : Nat) := credit k (m-2) - credit k m
def up (k m : Nat) := credit k (m+2) - credit k m

theorem increase (p : D₀.Perm (Before r s U X Y Z ++ P))
    (g : [r,s,U,X,Y,Z].Nodup) (k : Nat) :
    (low (Before X Y Z r s U ++ P) k : Int) - low D₀ k =
      (down k (D₀.count r) + down k (D₀.count s) + down k (D₀.count U)) +
      (up k (D₀.count X) + up k (D₀.count Y) + up k (D₀.count Z)) := by
  have w := low_delta g (before_skip p) k
  have u := before_count g p
  have v := before_count (reverse_six g) (Perm.refl (Before X Y Z r s U ++ P))
  obtain ⟨a,b,c,e,f,h⟩ := u
  obtain ⟨t,j,l,m,n,o⟩ := v
  rw [w]
  simp only [map_cons,map_nil,sum_cons,sum_nil,down,up,m,n,o,t,j,l,a,b,c,e,f,h]
  simp only [show ∀ n : Nat, n+3-2=n+1 by intro;omega,
    show ∀ n : Nat, n+1+2=n+3 by intro;omega]
  omega

def hit (n k : Nat) : Int := if n=k then 1 else 0

theorem four_down {n : Nat} (e : 3 ≤ n) : down 4 (2*n) = 4 * hit (2*n) 6 := by
  unfold down credit hit
  split <;> split <;> split <;> omega

theorem four_up {n : Nat} (e : 2 ≤ n) : up 4 (2*n) = -4 * hit (2*n) 4 := by
  unfold up credit hit
  split <;> split <;> split <;> omega

theorem six_down {n : Nat} (e : 3 ≤ n) (u : 2*n < 10) :
    down 6 (2*n) = 6 - 8 * hit (2*n) 6 := by
  unfold down credit hit
  split <;> split <;> split <;> omega

theorem six_up {n : Nat} (e : 2 ≤ n) :
    up 6 (2*n) = 8 * hit (2*n) 4 - 6 + (if 8 ≤ 2*n then 6 else 0) := by
  unfold up credit hit
  split <;> split <;> split <;> split <;> omega

end Net
end Crown.Frame
