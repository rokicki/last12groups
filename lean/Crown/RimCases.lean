import Crown.Lower
import Crown.FourBill

/-! The tests at an open and a closed patch are minimum-cost walk
tests. Repeated states and repeated physical rim positions are allowed. -/
namespace Crown.Frame
open List Col
open Class12 (D Row Rows Paint par par_perm Integral Exact roll roll_perm
  Motion Rotates Rotations on_set injective_on map_extends nodup_cons_parts
  row_sub allperm par_point par_map par_xor par_agree)
variable {d : Job} {F : Frame d} {u : F.Names} {P Q : Rows} {r s : Row} {n : Int}

namespace One
open Net (hit)


def links (B : Book) := B.links.toList
def rimMatrix (B : Book) : Matrix Nat Nat :=
  gather Prod.fst (fun k => (k.2,B.extra k)) (links B)

def rimCosts (g : Matrix Nat Nat) (m : Bounds Nat) : Nat -> Bounds Nat
  | 0 => m
  | n+1 => advanceCosts g (rimCosts g m n)

def closedRims (B : Book) :=
  let g := rimMatrix B
  (distinct ((links B).map Prod.fst)).all fun i =>
    floorTest (rimCosts g (improve ∅ i 0) 6) i (6*scale)

def firstCosts (B : Book) (E : Ends) :=
  collect (links B) Prod.fst (fun k => E.start k.1)

def openRims (B : Book) (E : Ends) :=
  (rimCosts (rimMatrix B) (firstCosts B E) 4).toList.all fun z =>
    decide (6*scale ≤ z.2 + E.stop z.1 + highFee)

def allRims (B : Book) (E : Ends) := closedRims B && openRims B E

variable {B : Book} {E : Ends} {i j k l m n : Nat} {s : Bounds Nat}
  {v : Nat} {c : Int}

theorem link_list (x : B.joins (i,j)) : (i,j) ∈ links B :=
  Std.HashSet.mem_toList.mpr (Std.HashSet.contains_iff_mem.mp x)

theorem rim_next (p : Covers (rimCosts (rimMatrix B) s v) i c)
    (x : B.joins (i,j)) :
    Covers (rimCosts (rimMatrix B) s (v+1)) j (c+B.extra (i,j)) :=
  advance_bound p (gather_mem Prod.fst (fun k => (k.2,B.extra k)) (link_list x))

attribute [local irreducible] Book.extra Book.joins rimMatrix firstCosts rimCosts

theorem closed_bill (t : allRims B E)
    (a : B.joins (i,j)) (b : B.joins (j,k)) (c : B.joins (k,l))
    (d : B.joins (l,m)) (e : B.joins (m,n)) (f : B.joins (n,i)) :
    6*scale ≤ B.extra (i,j)+B.extra (j,k)+B.extra (k,l)+B.extra (l,m)+
      B.extra (m,n)+B.extra (n,i) := by
  have h := (Bool.and_eq_true_iff.mp t).1
  rw [closedRims] at h
  have w := pass_case h (mem_distinct.mpr (mem_map_of_mem (f:=Prod.fst) (link_list a)))
  have z : Covers (rimCosts (rimMatrix B) (improve ∅ i 0) 0) i 0 := by
    rw [rimCosts];exact improve_self _ _ _
  have r := rim_next (rim_next (rim_next (rim_next (rim_next (rim_next z a) b) c) d) e) f
  simpa only [Int.zero_add] using r.bound w

theorem open_bill (t : allRims B E)
    (a : B.joins (i,j)) (b : B.joins (j,k)) (c : B.joins (k,l)) (d : B.joins (l,m)) :
    6*scale ≤ E.start i + B.extra (i,j)+B.extra (j,k)+B.extra (k,l)+B.extra (l,m)+
      E.stop m + highFee := by
  have h := (Bool.and_eq_true_iff.mp t).2
  rw [openRims] at h
  have z : Covers (rimCosts (rimMatrix B) (firstCosts B E) 0) i (E.start i) := by
    rw [rimCosts,firstCosts];exact collect_mem (link_list a) Prod.fst (fun k => E.start k.1)
  obtain ⟨v,u,r⟩ := (rim_next (rim_next (rim_next (rim_next z a) b) c) d).listing
  have g := pass_case h u
  change decide (6*scale ≤ v + E.stop m + highFee) = true at g
  have k := of_decide_eq_true g
  exact Int.le_trans k (Int.add_le_add_right (Int.add_le_add_right r _) _)
end One
end Crown.Frame
