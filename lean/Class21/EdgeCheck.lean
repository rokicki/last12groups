import Class21.Table
/-!
Separate the two independent outer arguments b,d by taking the
maximum over each. The added 15 keeps all differences nonnegative.
-/
namespace Class21.Cert
open List
set_option maxHeartbeats 25000000
set_option maxRecDepth 4000

def biggest (l : List Tag) (f : Tag → Nat) : Nat := l.foldr (fun b k => max (f b) k) 0

theorem le_biggest {b} {l : List Tag} (h : b ∈ l) (f : Tag → Nat) :
    f b ≤ biggest l f := by
  induction l with
  | nil => simp at h
  | cons e l ih =>
    change _ ≤ max (f e) (biggest l f)
    rcases mem_cons.mp h with rfl|k
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih k) (Nat.le_max_right _ _)

def peak (a l i c : Tag) := biggest (right i) fun b =>
  weights.V a l i b + 15 - weights.A c l i b

def edgeOK (i : Tag) : Bool :=
  (left i).all fun l =>
  (left l).all fun a =>
  (left (P i)).all fun c =>
  decide (peak a l i c + peak c (P i) (N l) a ≤ 24)

theorem bounds : tags.all edgeOK = true := by decide +kernel

theorem edges : EdgeProof weights := by
  constructor
  intro l i a b c d hv ha hb hc hd
  have h := all_eq_true.mp bounds i (mem_tags i)
  simp only [edgeOK,all_eq_true,decide_eq_true_eq] at h
  have e := h l (mem_left _ _ hv) a (mem_left _ _ ha) c (mem_left _ _ hc)
  have u : weights.V a l i b + 15 - weights.A c l i b ≤ peak a l i c :=
    le_biggest (mem_right _ _ hb) (fun z => weights.V a l i z + 15 - weights.A c l i z)
  have v : weights.V c (P i) (N l) d + 15 - weights.A a (P i) (N l) d ≤
      peak c (P i) (N l) a :=
    le_biggest (mem_right _ _ hd)
      (fun z => weights.V c (P i) (N l) z + 15 - weights.A a (P i) (N l) z)
  unfold Prices.edge
  omega

end Class21.Cert
