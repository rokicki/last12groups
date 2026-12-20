import Crown.Split
/-! Comparing exact numbers of fours, sixes and eights, with an
unknown high neighbor recorded as an eight. -/
namespace Crown.Frame
open List Col
open Class12 (D Row Rows Paint par par_perm Integral Exact roll roll_perm
  Motion Rotates Rotations on_set injective_on map_extends nodup_cons_parts
  row_sub allperm par_point par_map par_xor par_agree)
variable {d : Job} {F : Frame d} {u : F.Names} {P Q : Rows} {r s : Row} {n : Int}

namespace Net
variable {T : Net F} {i j : D}

def dif (n h u v k : Nat) :=
  hit h k + hit (n-h) k + hit (u+v) k - (hit n k + hit u k + hit v k)

def fine (n h u v : Nat) :=
  ¬ lexGain (dif n h u v 4) (dif n h u v 6) (dif n h u v 8)

def even4 (n : Nat) := 4 ≤ n ∧ n%2 = 0

theorem credit_low {n : Nat} (h : even4 n) :
    credit 4 n = 4*hit n 4 ∧
    credit 6 n = credit 4 n + 6*hit n 6 ∧
    credit 8 n = credit 6 n + 8*hit n 8 := by
  unfold even4 at h
  unfold credit hit
  constructor
  · split <;> split <;> omega
  constructor <;> split <;> split <;> split <;> omega

variable {a b h u v : Nat}
theorem exact_cut (p : even4 a) (q : even4 h) (r : even4 (a-h))
    (s : even4 u) (t : even4 v) (k : CutOK a h u v) : fine a h u v := by
  have w : even4 (u+v) := by unfold even4 at *;constructor <;> omega
  have eq (k : Nat) {prev : Nat -> Int}
      (y : ∀ n, even4 n -> credit k n = prev n + k * hit n k) :
      benefit a h u v k =
        prev h + prev (a-h) + prev (u+v) - (prev a + prev u + prev v) +
        k*dif a h u v k := by
    rw [benefit,dif,y _ p,y _ q,y _ r,y _ s,y _ t,y _ w]
    simp only [Int.mul_sub,Int.mul_add]
    omega
  have g := eq 4 (prev:=fun _ => 0) (fun _ h => by rw [(credit_low h).1];simp)
  have j : benefit a h u v 6 = benefit a h u v 4 + 6*dif a h u v 6 :=
    eq 6 (prev:=credit 4) (fun _ h => (credit_low h).2.1)
  have l : benefit a h u v 8 = benefit a h u v 6 + 8*dif a h u v 8 :=
    eq 8 (prev:=credit 6) (fun _ h => (credit_low h).2.2)
  unfold CutOK lexGain at k
  unfold fine lexGain
  omega

theorem truncate_cut (s : 4 ≤ u) (t : 4 ≤ v) (k : fine a h u v) :
    fine a h (min u 8) (min v 8) := by
  have p (n m) (l : m < 8) : hit (min n 8) m = hit n m := by
    unfold hit; split <;> split <;> omega
  have q (n) : hit n 8 ≤ hit (min n 8) 8 := by
    unfold hit; split <;> split <;> omega
  have r (m) (l : m ≤ 8) : hit (min u 8 + min v 8) m = hit (u+v) m := by
    unfold hit; split <;> split <;> omega
  unfold fine lexGain dif at *
  rw [p u 4 (by decide),p v 4 (by decide),p u 6 (by decide),p v 6 (by decide),
    r 4 (by decide),r 6 (by decide),r 8 (by decide)]
  have := q u
  have := q v
  omega

theorem ten (p : even4 v) (w : v ≠ 4) (e : h=4 ∨ h=6)
    (t : fine 10 h 4 v) : v=6 := by
  apply Classical.byContradiction
  intro z
  unfold even4 at p
  have g : 8 ≤ v := by omega
  have q (j : Nat) (k : j ≤ 6) : hit v j = 0 ∧ hit (4+v) j = 0 := by
    simp [hit,show v ≠ j by omega,show 4+v ≠ j by omega]
  apply t
  right
  refine ⟨?_,Or.inl ?_⟩
  · rcases e with rfl|rfl <;> rw [dif,(q 4 (by decide)).1,(q 4 (by decide)).2] <;> decide
  · rcases e with rfl|rfl <;> rw [dif,(q 6 (by decide)).1,(q 6 (by decide)).2] <;> decide

end Net
end Crown.Frame
