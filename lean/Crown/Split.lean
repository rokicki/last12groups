import Crown.Survivors

/-! The comparison for cutting any proper even sector of zero load. -/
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
variable {A B : List Tile} {t : Tile}
variable {X V : Paint} {π : Ray -> Ray}

variable {L M : Loop} {k : Nat} {U : Net F}

def benefit (n h u v k : Nat) :=
  credit k h + credit k (n-h) + credit k (u+v) -
    (credit k n + credit k u + credit k v)

def lexGain (a b c : Int) := 0 < a ∨ a = 0 ∧ (0 < b ∨ b = 0 ∧ 0 < c)

def CutOK (n h u v : Nat) :=
  ¬ lexGain (benefit n h u v 4) (benefit n h u v 6) (benefit n h u v 8)

namespace Sector
variable (g : T.Sector a b L)
include g

theorem score (k : Nat) :
    (low (splitNames T a b L) k : Int) - low T.heap k =
      benefit (T.val a) (a::L).length (T.val a.rev) (T.val b.rev) k := by
  obtain ⟨i,j,l,m⟩ := g.four_counts
  rw [low_delta g.names_nd g.other_count]
  have z : credit k 0 = 0 := by simp [credit]
  simp only [map_cons,map_nil,sum_cons,sum_nil,i,j,l,m,heap_count g.left.here.1,
    heap_count g.left.rev.here.1,heap_count g.right.rev.here.1,
    count_eq_zero.mpr T.empty_tag,z,benefit,val]
  omega

theorem rule (t : T.Best) : CutOK (T.val a) (a::L).length (T.val a.rev) (T.val b.rev) := by
  obtain ⟨U,e⟩ := g.exchange_exists
  have h := g.prohibit e t
  unfold CutOK
  rw [<-g.score,<-g.score,<-g.score,lexGain]
  unfold Ahead at h
  omega

theorem restrictions (t : T.Best) :
    T.ink a ≠ T.ink b.rev ∧ T.ink b ≠ T.ink a.rev ∧
    ((a::L).length = 4 -> ∀ c ∈ L, T.val c.rev ≠ 4) ∧
    CutOK (T.val a) (a::L).length (T.val a.rev) (T.val b.rev) := by
  obtain ⟨U,e⟩ := g.exchange_exists
  exact ⟨(g.clash e).1,(g.clash e).2,fun n _ h => g.four_clear e n h,g.rule t⟩

end Sector

end Net
end Crown.Frame
