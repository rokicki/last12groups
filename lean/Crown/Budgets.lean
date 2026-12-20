import Crown.Crossing
/-! Expense at every vertex of degree greater than four. -/
namespace Crown.Frame
open List Col
open Class12 (D Row Rows Paint par par_perm Integral Exact roll roll_perm
  Motion Rotates Rotations on_set injective_on map_extends nodup_cons_parts
  row_sub allperm par_point par_map par_xor par_agree)
variable {d : Job} {F : Frame d} {u : F.Names} {P Q : Rows} {r s : Row} {n : Int}

namespace One
open Net (hit)

variable {B : Book} {l : List Arc} {i j m : Nat}
namespace Ways

theorem pushed (w : Travels i l j) (B : Book) :
    way i (l.map (road B)) j ∧ span (l.map (road B))=duration l ∧
    rise (l.map (road B))=height l ∧
    loss (l.map (road B))=(duration l:Int)*blockUnit+B.potential j-B.potential i-outlay B l := by
  induction l generalizing i with
  | nil =>
    rw [Travels] at w
    subst j
    refine ⟨rfl,rfl,rfl,?_⟩
    simp [duration,outlay]
  | cons e l ih =>
    rw [Travels] at w
    obtain ⟨z,x,y,v⟩ := ih w.2
    rw [map_cons,way,span_cons,rise_cons,loss_cons,x,y,v]
    refine ⟨⟨w.1,z⟩,?_,?_,?_⟩
    · simp [duration,road]
    · simp [height,road]
    · simp only [duration,outlay,map_cons,sum_cons,road,toll,w.1,blockUnit]
      omega

theorem all_valid (h : highPrices B) : sound (roads B) := by
  intro a e
  obtain ⟨b,m,rfl⟩ := mem_map.mp (mem_distinct.mp e)
  have k := (Bool.and_eq_true_iff.mp (all_eq_true.mp h b m)).2
  rw [Road.valid,decide_eq_true_eq] at k
  exact ⟨k.1,k.2.1,k.2.2.1⟩

theorem big_budget (h : allHigh B) (w : Travels i l i) (s : l ⊆ highList)
    (y : duration l=2*m) (lo : 6 ≤ m) (z : m≤14 -> height l=0) :
    outlay B l ≤ ((duration l:Int)-6)*scale := by
  obtain ⟨k,n,e,c⟩ := pushed w B
  have u : l.map (road B) ⊆ roads B := by
    intro a t
    obtain ⟨b,r,rfl⟩ := mem_map.mp t
    exact mem_distinct.mpr (mem_map_of_mem (s r))
  rw [allHigh,Bool.and_eq_true] at h
  have gg := all_valid h.1
  rw [blockUnit] at c
  rw [scale]
  by_cases hi : m≤14
  · have f := circuit gg h.2 u k (n.trans y) (e.trans (z hi)) lo hi
    rw [goal,rateUnit] at f;omega
  · have t := (gg.sub u).positive
    omega
end Ways
end One
end Crown.Frame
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


variable {B : Book} {L : Bans}

theorem long_bound (ha : T.ok a) (u : 12≤T.val a) (t : T.Best)
    (f : T.Avoids L) (e : Ways.allHigh B) : T.affordable B a := by
  obtain ⟨b,hb,y,p⟩ := start_exists ha (by omega) B
  obtain ⟨l,k,h⟩ := circumference hb t f p
  obtain ⟨w,z,d⟩ := k.complete hb h
  have j : T.val b=T.val a := congrArg deg y
  have r : duration l=2*(T.home b).length := h
  have g := Ways.big_budget e w (k.high hb (by omega) p) r (by omega)
    (fun m => z.trans (motion_zero hb p.1.1 (by omega)))
  rw [d,h,j,y] at g
  exact g

structure ExpenseTests (B : Book) (L : Bans) : Prop where
  small : allSmall B L
  big : Ways.allHigh B

theorem ExpenseTests.every (c : ExpenseTests B L) (t : T.Best) (f : T.Avoids L)
    (ha : T.ok a) (v : T.val a≠4) : T.affordable B a := by
  by_cases w : T.val a≤10
  · exact small_bound ha v w t f c.small
  have j : T.val a=2*(T.home a).length := rfl
  exact long_bound ha (by omega) t f c.big

theorem ExpenseTests.funded (c : ExpenseTests B L) (t : T.Best) (f : T.Avoids L) :
    T.Funded B := all_paid t f c.small (Bool.and_eq_true_iff.mp c.big).1
end


end Net
end Crown.Frame
