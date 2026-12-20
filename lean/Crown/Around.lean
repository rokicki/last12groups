import Crown.Walk

/-! Read the link from an arbitrary ray. -/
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
def ring (T : Net F) (a : Ray) := walk T.spin a (T.val a)
abbrev ray (T : Net F) (a : Ray) := advance T.spin a

theorem ok.read (h : T.ok a) :
    (T.ring a).Perm (T.fan (T.home a)) ∧ T.ray a (T.val a) = a := by
  have m := reading (fan_rotate h.here.1) h.here.2
  rwa [fanlen] at m

theorem ok.nd (h : T.ok a) : (T.ring a).Nodup :=
  h.read.1.nodup_iff.mpr (fan_nd h.here.1)

theorem ok.adv (h : T.ok a) (i : Nat) : T.ok (T.ray a i) := by
  induction i with
  | zero => exact h
  | succ i ih => exact ih.spin

theorem ok.loc (h : T.ok a) (i : Nat) : T.home (T.ray a i) = T.home a := by
  induction i with
  | zero => rfl
  | succ i ih => exact (spin_home (h.adv i)).trans ih

theorem ok.ident (h : T.ok a) {i j : Nat} (hi : i < T.val a) (hj : j < T.val a)
    (eq : T.ray a i = T.ray a j) : i=j := walk_unique h.nd hi hj eq

theorem ok.returns (h : T.ok a) {j : Nat} (hj : 0 < j) (eq : T.ray a j = a) :
    T.val a ≤ j := by
  by_cases l : j < T.val a
  · have t := h.ident l (show 0 < T.val a from by omega) eq
    omega
  · omega

theorem member (ha : T.ok a) (hb : T.ok b) :
    b ∈ T.ring a ↔ T.home b = T.home a :=
  ha.read.1.mem_iff.trans ⟨fun u => origin ha.here.1 u,from_home hb⟩

theorem relative (ha : T.ok a) (hb : T.ok b) (u : T.home b = T.home a) :
    ∃ i < T.val a, T.ray a i = b := walk_in.mp ((member ha hb).mpr u)

theorem ok.short (ha : T.ok a) (lt : T.val a < if d=.C1 then 92 else 26) :
    ((T.home a).map T.delta).sum = 0 :=
  (zero_or_long ha.here.1).resolve_right (Nat.not_le_of_lt lt)

theorem sum_fan (h : r ∈ T.Z) :
    ((T.fan r).map T.jumpR).sum = (r.map T.delta).sum := by
  have k : r ⊆ T.E := fun _ => mem h
  clear h
  induction r with
  | nil => rfl
  | cons i r ih =>
    have e := k (a:=i) mem_cons_self
    have t := (basic (ve e)).2
    rw [pv e,same_stop e] at t
    change T.jumpR (i,false) + (T.jumpR (T.q i,true) + ((T.fan r).map T.jumpR).sum) = _
    rw [ih (fun _ a => k (mem_cons_of_mem _ a)),map_cons,sum_cons,<-Int.add_assoc]
    change entry d (T.b i) (T.stop i) + -entry d (T.a (T.q i)) (T.start (T.q i)) + _ = _
    rw [t.1,t.2.1,delta,Int.sub_eq_add_neg]

theorem ok.balance (ha : T.ok a) (lt : T.val a < if d=.C1 then 92 else 26) :
    ((T.ring a).map T.jumpR).sum = 0 := by
  rw [sum_eq (ha.read.1.map _),sum_fan ha.here.1,ha.short lt]

theorem ok.before (ha : T.ok a) :
    ∃ b, T.ok b ∧ T.spin b = a := by
  refine ⟨T.side (T.side a.rev),ha.rev.side.side,?_⟩
  rw [<-rev_side,third ha.rev,Ray.rev_rev]

theorem ok.again (ha : T.ok a) : T.spin (T.spin a) ≠ a := by
  intro h
  have k := ha.returns (show 0 < 2 from by decide) h
  have := ha.size
  omega

theorem distinct_corner (ha : T.ok a) :
    T.home (T.side a) ≠ T.home (T.side a.rev) := by
  intro e
  have l := determined ha.spin ha.rev.side.side
    (by rw [spin_home ha,next_vertex ha.rev,Ray.rev_rev]) (by
        rw [rev_side,spin_home ha.rev.side]
        exact e)
  exact ha.again (by rw [l,<-rev_side,third ha.rev,Ray.rev_rev])

end

end Net
end Crown.Frame
