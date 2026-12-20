import Five.OneTurn

/-! Propagate upper bounds on the cumulative price by keeping
the least negative expense at each state. -/
namespace Crown.Frame.Sight
open List Col
variable {α : Type} {u v : Nat} {c : Col} {s t : Tone}

open Class12 (roll)

variable {P : Fees} {C : Registry} {S : Stock} {b : Bundle} {p : Pin} {G : Graph} {e : Line}

variable {s : Loop} {k : Nat} {x y z : Int} {a d i j : Nat}

variable {n : Nat} {l : List Arc} {r : Arc}

theorem progress_bound {m : Bounds Nat} (h : k<s.n) (c : s.Closed) (f : s.Follows G)
    (u : Covers m (s.weighted P G k).src x) (n : Nat) :
    Covers (progress (matrix (G.expand P)) n m)
      (s.weighted P G (advance (nextN s.n) k n)).src
      (x-fees ((walk (nextN s.n) k n).map (s.weighted P G))) := by
  induction n generalizing k m x with
  | zero => simpa [progress,advance,fees,walk] using u
  | succ n ih =>
    have e := Loop.expanded c f h P
    have t := advance_bound u (gather_mem Arc.src (fun e => (e.dst,-e.fee)) e)
    simp only [Loop.linked c h] at t
    have z := ih (nextN_lt h) t
    simp only [progress,matrix,advance_self] at z
    simp only [progress,advance,walk,map_cons,fees,sum_cons] at z ⊢
    rw [show x - ((s.weighted P G k).fee +
        (map Arc.fee (map (s.weighted P G) (walk (nextN s.n) (nextN s.n k) n))).sum) =
        x + -(s.weighted P G k).fee -
        (map Arc.fee (map (s.weighted P G) (walk (nextN s.n) (nextN s.n k) n))).sum by omega]
    exact z

theorem turn_bound (c : s.Closed) (f : s.Follows G)
    (layer : ∀ k<s.n, (s.edge k).pos=k)
    (test : turnTest (G.expand P) s.n) : s.expenses P ≤ allowance s.n := by
  let k := startAt (G.expand P) s.n
  have h : k<s.n := of_decide_eq_true (Bool.and_eq_true_iff.mp test).1
  have e : (s.weighted P G k).src ∈ starters (G.expand P) k :=
    mem_distinct.mpr (mem_map_of_mem (mem_filter.mpr ⟨Loop.expanded c f h P,beq_iff_eq.mpr (layer k h)⟩))
  have q := pass_case (Bool.and_eq_true_iff.mp test).2 e
  have u := progress_bound h c f (improve_self ∅ (s.weighted P G k).src 0) s.n
  obtain ⟨r,w⟩ := read_turn h
  rw [w] at u
  have v := u.bound q
  have a := sum_eq ((r.map (s.weighted P G)).map Arc.fee)
  rw [← s.sum_weighted P G]
  unfold fees Loop.arcs at *
  omega

def mediumTest (C : Registry) (P : Fees) (G : Graph) :=
  turnTest (G.expand P) (C.M.get (G.j-1)).length

end Crown.Frame.Sight

namespace Crown.Frame
open List Col
open Class12 (D Row Rows Paint par par_perm Integral Exact roll roll_perm
  Motion Rotates Rotations on_set injective_on map_extends nodup_cons_parts
  row_sub allperm par_point par_map par_xor par_agree)

namespace Net
variable {T : Net five} {i j : D}
variable {a b c : Ray}

noncomputable section
open Classical

open Sight
variable {i0 : Col}
variable {sense : Bool} {axis : Col}

variable {k : Nat} {w : List Nat}

variable {i : Col} {h : Bool} {B : Bans}

variable {C : Registry} {H : Hub} {v u0 : Reader} {l : List Reader} {j : Nat}


theorem Ride.medium_ok {G : Graph} {P : Fees} (r : T.Ride C v j)
    (f : (T.trip C v j).Follows G) (u : G.j≠0) (q : mediumTest C P G) :
    (T.trip C v j).expenses P ≤ allowance (T.val v.1) := by
  have e : j=G.j := f.1
  have y : j≠0 := e.symm ▸ u
  unfold mediumTest at q
  rw [← e,r.count y] at q
  exact turn_bound r.closed f (fun k _ => by rw [Ride.pos_at,ite_eq_right y]) q

end


end Net
end Crown.Frame
