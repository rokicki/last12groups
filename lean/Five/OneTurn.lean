import Five.Expansion
import Crown.Lower

/-! Shifting the triple fees by one step preserves their sum.
A single circuit can start in any layer. -/
namespace Crown.Frame.Sight
open List Col
variable {α : Type} {u v : Nat} {c : Col} {s t : Tone}

open Class12 (roll)

variable {P : Fees} {C : Registry} {S : Stock} {b : Bundle} {p : Pin} {G : Graph} {e : Line}

variable {s : Loop} {k : Nat} {x y z : Int} {a d i j : Nat}

variable {n : Nat} {l : List Arc} {r : Arc}

theorem roll_range (n : Nat) : (range n).map (nextN n) = roll (range n) := by
  cases n with
  | zero => rfl
  | succ n =>
    have h : (range n).map (nextN (n+1)) = (range n).map Nat.succ :=
      map_inj_left.mpr fun _ e => ite_eq_left (Nat.succ_lt_succ (mem_range.mp e))
    conv => lhs;rw [range_succ,map_append,h]
    rw [range_succ_eq_map,Class12.roll,map_cons,show nextN (n+1) n=0 by simp [nextN]]
    rfl

theorem prev_perm (n : Nat) : ((range n).map (prevN n)).Perm (range n) := by
  have h := ((Class12.roll_perm (range n)).symm.map (prevN n))
  rw [← roll_range,map_map] at h
  have u : (range n).map (prevN n ∘ nextN n) = (range n).map id :=
    map_inj_left.mpr (fun _ v => prevN_next (mem_range.mp v))
  rwa [u,map_id] at h

theorem read_turn (v : k<n) :
    (walk (nextN n) k n).Perm (range n) ∧ advance (nextN n) k n = k := by
  simpa only [length_range] using reading (roll_range n) (mem_range.mpr v)

def Loop.arcs (P : Fees) (G : Graph) (s : Loop) := (range s.n).map (s.weighted P G)
def fees (l : List Arc) := (l.map Arc.fee).sum

theorem Loop.sum_weighted (s : Loop) (P : Fees) (G : Graph) :
    fees (s.arcs P G) = s.expenses P := by
  have h := sum_eq ((prev_perm s.n).map (s.triple P))
  rw [map_map] at h
  unfold expenses bill
  simp only [fees,arcs,map_map,Function.comp_def,weighted,sum_plus] at h ⊢
  rw [h,Int.add_assoc]

theorem Loop.arcs_covered (c : s.Closed) (f : s.Follows G) (P : Fees) :
    s.arcs P G ⊆ G.expand P := by
  intro a e
  obtain ⟨k,h,rfl⟩ := mem_map.mp e
  exact expanded c f (mem_range.mp h) P

def matrix (l : List Arc) := gather Arc.src (fun e => (e.dst,-e.fee)) l
def progress (g : Matrix Nat Nat) (k : Nat) (m : Bounds Nat) := advance (advanceCosts g) m k
def capTest (g : Matrix Nat Nat) (n k : Nat) :=
  floorTest (progress g n (improve ∅ k 0)) k (-allowance n)

def starters (l : List Arc) (k : Nat) :=
  distinct ((l.filter (fun e => e.pos==k)).map Arc.src)

def startAt (l : List Arc) (n : Nat) :=
  ((range n).minOn? (fun k => (starters l k).length)).getD 0

def turnTest (l : List Arc) (n : Nat) :=
  let k := startAt l n
  let m := matrix l
  decide (k < n) && (starters l k).all (capTest m n)

end Crown.Frame.Sight
