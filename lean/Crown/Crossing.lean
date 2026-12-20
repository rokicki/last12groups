import Crown.Reachable
/-! Joining two retained halves bounds the loss on every circuit. -/
namespace Crown.Frame
open List Col
open Class12 (D Row Rows Paint par par_perm Integral Exact roll roll_perm
  Motion Rotates Rotations on_set injective_on map_extends nodup_cons_parts
  row_sub allperm par_point par_map par_xor par_agree)
variable {d : Job} {F : Frame d} {u : F.Names} {P Q : Rows} {r s : Row} {n : Int}

namespace One
open Net (hit)

namespace Ways
variable {i j k m n : Nat} {a b : Road} {p q l r g : List Road}

theorem first_node (w : way i p j) (h : above p) (s : p ⊆ g)
    (e : 0<span p) : i ∈ starts g := by
  cases p with
  | nil => simp at e
  | cons a p =>
    rw [way] at w
    have t := h [a] p rfl
    simp only [rise_cons,rise_nil,Int.add_zero] at t
    exact mem_distinct.mpr (mem_map.mpr ⟨a,mem_filter.mpr ⟨s mem_cons_self,
      decide_eq_true t⟩,w.1⟩)

theorem test_at (h : longTest g) (u : i ∈ starts g) (v : i ∈ starts (back g))
    (lo : 6 ≤ m) (hi : m ≤ 14) (a : m≤n+1) (b : n≤m+1) :
    join (half (edges g) i) (half (edges (back g)) i) m n := by
  have k : testRoot (edges g) (edges (back g)) i := by
    rw [longTest] at h
    have w := pass_case h u
    simp only [Bool.or_eq_true,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,
      Std.HashSet.contains_iff_mem,Std.HashSet.mem_ofList,contains_iff_mem,v,not_true,
      false_or] at w
    exact w
  rw [testRoot] at k
  have t := pass_case k (mem_range.mpr (show m-6<9 by omega))
  rw [Nat.sub_add_cancel lo,Bool.and_eq_true,Bool.and_eq_true] at t
  rcases (show n=m-1 ∨ n=m ∨ n=m+1 by omega) with rfl|rfl|rfl
  · exact t.1.1
  · exact t.1.2
  · exact t.2

theorem join_bound {A C : Levels} {x y h : Int}
    (z : join A C m n) (u : Covers (get A n) (j,h) x)
    (v : Covers (get C (2*m-n)) (j,h) y) : goal m ≤ x+y := by
  obtain ⟨l,r,e⟩ := u.listing
  rw [join] at z
  have w := pass_case z r
  change floorTest (get C (2*m-n)) (j,h) (goal m-l) at w
  have k := v.bound w
  omega

theorem cap_goal (u : 6≤m) (h : n≤m+1) : goal m ≤ cap n := by
  unfold goal cap rateUnit
  omega

theorem retained (gg : sound g) (u : l ⊆ g) (w : way i l j) (y : above l)
    (lo : 6≤m) (hi : m≤14) (h : span l≤m+1) (t : loss l<goal m) :
    Covers (get (half (edges g) i) (span l)) (j,rise l) (loss l) := by
  rw [half,get_tab _ _ (show span l≤15 by omega)]
  exact record_path gg u w y (Int.lt_of_lt_of_le t (cap_goal lo h))

theorem meeting (gg : sound g) (t : longTest g) (u : p++q ⊆ g)
    (w : way i (p++q) i) (s : span (p++q)=2*m) (y : above (p++q)) (z : rise (p++q)=0)
    (lo : 6≤m) (hi : m≤14) (a : m≤span p+1) (b : span p≤m+1) :
    goal m ≤ loss (p++q) := by
  obtain ⟨j,e,f⟩ := way_append.mp w
  obtain ⟨g₁,g₂⟩ := append_subset.mp u
  have bh := y.right z
  have r := backward_sub g₂
  have v := f.backwards
  rw [span_append] at s
  have n := span_back q
  have c := first_node e y.left g₁ (by omega)
  have d := first_node v bh r (by omega)
  have l := test_at t c d lo hi a b
  rw [loss_append]
  apply Classical.byContradiction
  intro h
  have t₁ := (gg.sub g₁).positive
  have t₂ := (gg.sub g₂).positive
  have l₁ := retained gg g₁ e y.left lo hi b (by omega)
  have l₂ := retained gg.backwards r v bh lo hi (by omega) (by rw [loss_back];omega)
  rw [rise_append] at z
  rw [show span (back q)=2*m-span p by omega,rise_back,loss_back,
    show -rise q=rise p by omega] at l₂
  exact h (join_bound l l₁ l₂)

theorem circuit (gg : sound g) (t : longTest g) (u : l ⊆ g) (w : way i l i)
    (s : span l=2*m) (z : rise l=0) (lo : 6≤m) (hi : m≤14) :
    goal m ≤ loss l := by
  obtain ⟨j,r,v,i,y,e,f,h⟩ := start_low z w u
  obtain ⟨p,q,rfl,a,b⟩ := halfway (gg.sub i) (e.trans s)
  rw [<-f]
  exact meeting gg t i v (e.trans s) h y lo hi a b
end Ways
end One
end Crown.Frame
