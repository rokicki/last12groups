import Crown.Socket
/-! Numeric octahedron tests in the coordinates of a triangle.
The three exterior lists correspond to the three corners. -/
namespace Crown.Frame
open List Col
open Class12 (D Row Rows Paint par par_perm Integral Exact roll roll_perm
  Motion Rotates Rotations on_set injective_on map_extends nodup_cons_parts
  row_sub allperm par_point par_map par_xor par_agree)
variable {d : Job} {F : Frame d} {u : F.Names} {P Q : Rows} {r s : Row} {n : Int}


def countPair (x : Tone) : Int := if x.pair then 1 else 0

def trigger (i j k : Col) (p u v w : Tone) :=
  !p.pair && u.has (mate i p.first) && v.has (mate j p.first) &&
    w.has (mate k p.first)

def capTest (i j k : Col) (p u v w : Tone) (s : Int) :=
  !trigger i j k p u v w || decide (s ≤ countPair u + countPair v + countPair w)

def triangleTest (i : Col) (h : Bool) (p u v w : Tone) (s : Int) :=
  capTest i (nextCol h i) (nextCol (!h) i) p u v w s

theorem cap_step (i j k : Col) (p u v w : Tone) (s : Int) :
    capTest i j k p u v w s = capTest j k i p v w u s := by
  simp only [capTest,trigger]
  rw [Int.add_assoc,Int.add_comm (countPair u)]
  simp only [Bool.and_left_comm,Bool.and_comm]
end Crown.Frame

namespace Crown.Frame
open List Col
open Class12 (D Row Rows Paint par par_perm Integral Exact roll roll_perm
  Motion Rotates Rotations on_set injective_on map_extends nodup_cons_parts
  row_sub allperm par_point par_map par_xor par_agree)
variable {d : Job} {F : Frame d} {u : F.Names} {P Q : Rows} {r s : Row} {n : Int}

namespace Net
variable {T : Net F} {i j : D}
variable {a b c : Ray}

noncomputable section
open Classical

theorem is_plain (_ha : T.ok a) (h : (T.offer a).pair = false) : T.plain a :=
  Classical.byContradiction (fun p => Bool.noConfusion (h.symm.trans ((paired T a).mpr p)))

theorem count_out (_ha : T.ok a) (v : T.free a) :
    countPair (T.offer a.rev) = hit (T.val (T.cap a)) 4 := by
  by_cases y : T.val (T.side a.rev) = 4 <;> simp [countPair,paired,hit,plain,v.rev,cap,y]

theorem Triple.offer (g : T.Triple a b c) : T.offer b=T.offer a := by
  rw [<-offer_side g.middle,g.2.2.2]

theorem Triple.plainB (g : T.Triple a b c) (k : T.plain a) : T.plain b :=
  g.2.2.1 ▸ g.2.1 ▸ (k.side g.first).side g.first.side

theorem Triple.oct_test (g : T.Triple a b c) (t : T.Best)
    (m : trigger (T.base a) (T.base b) (T.base c) (T.offer a)
      (T.offer b.rev) (T.offer c.rev) (T.offer a.rev)) :
    T.plain a ∧ Rule (T.val a) (T.val b) (T.val c)
      (T.val (T.cap b)) (T.val (T.cap c)) (T.val (T.cap a)) := by
  simp only [trigger,Bool.and_eq_true,Bool.not_eq_eq_eq_not,Bool.not_true] at m
  have p := is_plain g.first m.1.1.1
  rw [offer_plain p] at m
  obtain ⟨⟨⟨_,u⟩,v⟩,w⟩ := m
  refine ⟨p,g.octahedron t p ?_ ?_ ?_⟩
  · rw [oct,g.2.1]; exact (see g.first.rev).mp w
  · rw [oct,g.2.2.2,g.label];exact (see g.middle.rev).mp u
  · rw [oct,g.2.2.1,g.rotate.label,g.label];exact (see g.last.rev).mp v

theorem Triple.cap_test (g : T.Triple a b c) (t : T.Best)
    {s : Int} (y : s ≤ hit (T.val a) 6 + hit (T.val b) 6 + hit (T.val c) 6) :
    capTest (T.base a) (T.base b) (T.base c) (T.offer a)
      (T.offer b.rev) (T.offer c.rev) (T.offer a.rev) s := by
  rw [capTest,Bool.or_eq_true]
  by_cases u : trigger (T.base a) (T.base b) (T.base c) (T.offer a)
      (T.offer b.rev) (T.offer c.rev) (T.offer a.rev)
  · obtain ⟨p,h⟩ := g.oct_test t u
    have q := g.plainB p
    have r := g.rotate.plainB q
    right
    rw [decide_eq_true_eq,count_out g.middle q.1,count_out g.last r.1,count_out g.first p.1]
    exact Int.le_trans y h.1
  · exact Or.inl (by simp [u])

theorem Triple.triangle_test (g : T.Triple a b c) (t : T.Best)
    {s : Int} (y : s ≤ hit (T.val a) 6 + hit (T.val b) 6 + hit (T.val c) 6) :
    triangleTest (T.base a) a.2 (T.offer a) (T.offer b.rev) (T.offer c.rev)
      (T.offer a.rev) s := by
  rw [triangleTest,<-next_next,<-g.color,g.same,<-g.rotate.color]
  exact g.cap_test t y
end


end Net
end Crown.Frame
