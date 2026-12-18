import Class21.Table
namespace Class21.Cert
open List
set_option maxHeartbeats 25000000
set_option maxRecDepth 4000

def fourOK (i : Tag) : Bool :=
  (left i).all fun a =>
  (left (N i)).all fun b =>
  (left (N (N i))).all fun c =>
  (left (N (N (N i)))).all fun d =>
  decide (weights.A d a i (N b) + weights.A a b (N i) (N c) +
    weights.A b c (N (N i)) (N d) + weights.A c d (N (N (N i))) (N a) ≤ 28)

def fiveOK (i a : Tag) : Bool :=
  (left (N i)).all fun b =>
  (left (N (N i))).all fun c =>
  (left (N (N (N i)))).all fun d =>
  (left (N (N (N (N i))))).all fun e =>
  decide (weights.A e a i (N b) + weights.A a b (N i) (N c) +
    weights.A b c (N (N i)) (N d) + weights.A c d (N (N (N i))) (N e) +
    weights.A d e (N (N (N (N i)))) (N a) ≤ 39)

theorem quads : [5,9,18,22].all fourOK = true := by decide +kernel
theorem f0 : (left 0).all (fiveOK 0) = true := by decide +kernel
theorem f13 : (left 13).all (fiveOK 13) = true := by decide +kernel

theorem faces : FaceProof weights := by
  constructor
  · intro i a b c d hi ha hb hc hd
    have m : i ∈ [5,9,18,22] := by simpa [base4] using hi
    have t := all_eq_true.mp quads i m
    simp only [fourOK,all_eq_true,decide_eq_true_eq] at t
    exact t a (mem_left _ _ ha) b (mem_left _ _ hb) c (mem_left _ _ hc) d (mem_left _ _ hd)
  · intro i a b c d e hi ha hb hc hd he
    have t : (left i).all (fiveOK i) = true := by
      rcases hi with rfl|rfl
      · exact f0
      · exact f13
    have v := all_eq_true.mp t a (mem_left _ _ ha)
    simp only [fiveOK,all_eq_true,decide_eq_true_eq] at v
    exact v b (mem_left _ _ hb) c (mem_left _ _ hc) d (mem_left _ _ hd) e (mem_left _ _ he)
end Class21.Cert
