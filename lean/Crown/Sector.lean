import Crown.Exchange
/-! A proper even sector with zero signed load. -/
namespace Crown.Frame
open List Col
open Class12 (D Row Rows Paint par par_perm Integral Exact roll roll_perm
  Motion Rotates Rotations on_set injective_on map_extends nodup_cons_parts
  row_sub allperm par_point par_map par_xor par_agree)
variable {d : Job} {F : Frame d} {u : F.Names} {P Q : Rows} {r s : Row} {n : Int}

namespace Net
variable {T : Net F} {i j : D}
variable {a b c : Ray}

open Tile Loop
variable {A B : List Tile} {t : Tile}
variable {X V : Paint} {π : Ray -> Ray}

variable {L M : Loop} {k : Nat} {U : Net F}

structure Sector (T : Net F) (a b : Ray) (L : Loop) : Prop where
  left : T.ok a
  right : T.ok b
  same : T.home a = T.home b
  faces : a.2=b.2
  midpoint : T.center a = T.center b
  path : (a::L).map T.spin = L++[b]
  inside : ∀ c ∈ a::L, T.ok c ∧ T.home c = T.home a
  nd : (a::L).Nodup
  out : b ∉ a::L

theorem path_walk (T : Net F) (a : Ray) (n : Nat) :
    (walk T.spin a (n+1)).map T.spin =
    walk T.spin (T.spin a) n ++ [T.ray a (n+1)] := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [walk.eq_2 T.spin a,map_cons,ih,walk.eq_2 T.spin (T.spin a),cons_append]
    simp only [ray,advance,advance_self]

theorem step_load (ha : T.ok a) (n : Nat) :
    F.go (T.center a) (T.base a) ((walk T.spin a n).map T.jumpR).sum = T.center (T.ray a n) := by
  induction n generalizing a with
  | zero => exact F.zero _ _
  | succ n ih =>
    rw [walk,map_cons,sum_cons,<-F.add,step_ray ha,<-spin_base ha,ih ha.spin]
    rw [ray,advance_self];rfl

theorem sign_even (T : Net F) (a : Ray) (n : Nat) : (T.ray a (2*n)).2 = a.2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ,ray,advance,advance,spin_snd,spin_snd,Bool.not_not]
    exact ih

theorem proper (ha : T.ok a) (lt : k+1 < T.val a) (even : ∃ i, k+1=2*i)
    (zero : ((walk T.spin a (k+1)).map T.jumpR).sum = 0) :
    T.Sector a (T.ray a (k+1)) (walk T.spin (T.spin a) k) := by
  have sub : ∀ i ∈ walk T.spin a (k+1), T.ok i ∧ T.home i = T.home a := by
    intro c m
    obtain ⟨n,_,rfl⟩ := walk_in.mp m
    exact ⟨ha.adv n,ha.loc n⟩
  have h : T.ring a = walk T.spin a (k+1) ++
      walk T.spin (T.ray a (k+1)) (T.val a-(k+1)) := by
    rw [ring,<-walk_add,Nat.add_sub_of_le (by omega)]
  have nd := ha.nd
  rw [h] at nd
  have g := step_load ha (k+1)
  rw [zero,F.zero] at g
  refine ⟨ha,ha.adv _,(ha.loc _).symm,?_,g,path_walk _ _ _,sub,(nodup_append.mp nd).1,?_⟩
  · obtain ⟨i,e⟩ := even
    rw [e,sign_even]
  · intro h
    obtain ⟨n,t,w⟩ := walk_in.mp (show T.ray a (k+1) ∈ walk T.spin a (k+1) from h)
    have := ha.ident (Nat.lt_trans t lt) lt w
    omega

def exchangedSpin (T : Net F) (a b c : Ray) :=
  (exchange a b (T.side (exchange a b c))).rev

namespace Sector
variable (g : T.Sector a b L)
include g

theorem good (c : Ray) (h : T.ok c) : T.ok (exchange a b c) := by
  unfold exchange transpose
  split
  · exact g.right.rev
  split
  · exact g.left.rev
  exact h

theorem fixed (m : c ∈ a::L) : exchange a b c = c := by
  have t := (g.inside _ m).2
  apply exchange_off
  · rintro rfl
    exact (distinct_base g.left).symm t
  · intro e
    exact (distinct_base g.right).symm ((congrArg T.home e.symm).trans (t.trans g.same))

omit g in
theorem spin (c : Ray) : T.exchangedSpin a b c = transpose a b (T.spin (exchange a b c)) :=
  exchange_rev _ _ _

theorem inj {u v} (p : T.ok u) (q : T.ok v)
    (e : T.exchangedSpin a b u = T.exchangedSpin a b v) : u=v := by
  have t := congrArg (exchange a b) (Ray.rev_bij e)
  rw [exchange_undo,exchange_undo] at t
  have f := congrArg (exchange a b) (side_inj (g.good _ p) (g.good _ q) t)
  rwa [exchange_undo,exchange_undo] at f

theorem roll_left : (a::L).map (T.exchangedSpin a b) = roll (a::L) := by
  have n : a ∉ L := (nodup_cons.mp g.nd).1
  have m : b ∉ L := fun k => g.out (mem_cons_of_mem _ k)
  have e : L.map (transpose a b) = L := by
    conv => rhs; rw [<-map_id L]
    apply map_inj_left.mpr
    intro i k
    rw [transpose,ite_eq_right (fun f : i=a => n (f ▸ k)),ite_eq_right (fun f : i=b => m (f ▸ k))]
    rfl
  have v : (a::L).map (T.exchangedSpin a b) =
      ((a::L).map T.spin).map (transpose a b) := by
    rw [map_map]
    exact map_inj_left.mpr (fun i k => by rw [spin,g.fixed k];rfl)
  rw [v,g.path,map_append,e,map_cons,transpose_right];rfl

end Sector

end Net
end Crown.Frame
