import Class21.Table
import Class21.Distances

namespace Class21.Cert
open List
set_option maxHeartbeats 40000000
set_option maxRecDepth 4000

def valid (x y : RowData) (a l i b : Tag) (w : Nat) : Bool := by
  exact decide (x.rank ≤ topRank ∧ w ≤ 32 ∧
    (∀ s : I, Packed.check (min topRank (min x.rank y.rank + 1))
      (x.dist s) (y.dist (s+turn i)) w = true) ∧
    (x.rank < topRank → x.rank ≤ y.rank →
       16+x.val x.rank 0 ≤ w + y.val x.rank (turn i)) ∧
    (x.rank=topRank → y.rank=topRank → 4 ≤ w ∧ i ≠ b ∧ a=i ∧ l=b))

def vertexOK (i : Tag) : Bool :=
  (left i).all fun l =>
  (left l).all fun a =>
  (right i).all fun b =>
    valid (data a l i) (data l i b) a l i b (weights.V a l i b)

theorem paths : tags.all vertexOK = true := by decide +kernel

theorem vertices : VertexProof weights data := by
  constructor
  intro a l i b p q r
  have h := all_eq_true.mp paths i (mem_tags i)
  simp only [vertexOK,all_eq_true] at h
  have v := h l (mem_left _ _ q) a (mem_left _ _ p) b (mem_right _ _ r)
  simp only [valid,decide_eq_true_eq] at v
  exact v

end Class21.Cert
