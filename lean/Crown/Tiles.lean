import Crown.Transfer
/-! The cost of walking one, two or three faces to the next start. -/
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


variable {L : Bans} {B : Book}

def subtotal (T : Net F) (a : Ray) (k : Nat) (w : Ray -> Int) :=
  ((walk T.spin a k).map w).sum

structure TileAt (T : Net F) (L : Bans) (B : Book) (a : Ray) (e : Arc) : Prop where
  mem : e ∈ T.listAt L a
  left : e.src=T.point a
  right : e.dst=T.point (T.ray a e.len)
  positive : 0 < e.len
  step : e.step=T.subtotal a e.len T.motion
  cost : e.cash.pay B=T.subtotal a e.len (T.spend B)
  ends : T.startAt B (T.ray a e.len)
  inside : ∀ m, 0 < m -> m < e.len -> ¬T.startAt B (T.ray a m)

theorem plain_tile (ha : T.ok a) (t : T.Best) (f : T.Avoids L)
    (p : T.startAt B a) (v : T.val (T.spin a).rev≠4) (u : ¬T.merged B a) :
    T.TileAt L B a (T.singleArc L a) := by
  have y : T.plain a := ⟨p.1,v⟩
  refine ⟨plain_arc ha t f y,state_gate ha L,state_gate ha.spin L,Nat.zero_lt_succ _, ?_,?_,?_,?_⟩
  · change (T.gate L a).jump=T.subtotal a 1 T.motion
    simp only [jump_gate ha,subtotal,walk,map_cons,map_nil,sum_cons,sum_nil,Int.add_zero]
  · rw [(single_read ha y B L).2]
    change _=T.subtotal a 1 _
    simp [subtotal,walk,spend,ordinary,p.1,v,bonus,u]
  · change T.startAt B (T.spin a)
    rw [startAt,prev_spin ha]
    exact ⟨⟨by rw [spin_val ha];exact p.1.1,v⟩,u,p.2.1⟩
  · change ∀ m, 0<m -> m<1 -> _
    intro m hm h;omega

theorem pair_tile (ha : T.ok a) (t : T.Best) (f : T.Avoids L)
    (p : T.startAt B a) (v : T.val (T.spin a).rev=4) (u : ¬T.merged B a) :
    T.TileAt L B a (T.pairArc L a) := by
  have bad : ¬T.free (T.spin a) := fun g => g.2 v
  refine ⟨pair_arc ha t f p.1 v,state_gate ha L,state_gate ha.spin.spin L,Nat.zero_lt_succ _, ?_,?_,?_,?_⟩
  · change (T.gate L a).jump+(T.gate L (T.spin a)).jump=T.subtotal a 2 T.motion
    simp only [jump_gate ha,jump_gate ha.spin,subtotal,walk,map_cons,map_nil,sum_cons,sum_nil,Int.add_zero]
  · rw [pair_read ha v]
    change T.dFee B (T.spin a).rev=T.subtotal a 2 _
    simp only [subtotal,walk,map_cons,map_nil,sum_cons,sum_nil,spend_free bad,Int.add_zero]
    simp [spend,ordinary,p.1,v,bonus,u]
  · change T.startAt B (T.spin (T.spin a))
    rw [startAt,prev_spin ha.spin,prev_spin ha]
    exact ⟨nonfour_next ha.spin v,fun k => bad k.1.free,u⟩
  · change ∀ m, 0<m -> m<2 -> _
    intro m hm h;have : m=1 := by omega
    subst m;exact fun k => bad k.1

theorem rim_tile (ha : T.ok a) (t : T.Best) (f : T.Avoids L)
    (u : T.merged B a) : T.TileAt L B a (T.rimArc L a) := by
  refine ⟨rim_arc ha t f u.1,state_gate ha L,state_gate ha.spin.spin.spin L,Nat.zero_lt_succ _, ?_,?_,?_,?_⟩
  · change (T.gate L a).jump+(T.gate L (T.spin a)).jump+
      (T.gate L (T.spin (T.spin a))).jump=T.subtotal a 3 T.motion
    simp only [jump_gate ha,jump_gate ha.spin,jump_gate ha.spin.spin,subtotal,walk,
      map_cons,map_nil,sum_cons,sum_nil,Int.add_zero,Int.add_assoc]
  · rw [rim_read ha u.1]
    change B.extra (T.reach a)=T.subtotal a 3 _
    simp only [subtotal,walk,map_cons,map_nil,sum_cons,sum_nil,spend,bonus,
      ite_eq_left u,ite_eq_right u.next,ite_eq_right u.next2,threeFees]
    omega
  · change T.startAt B (T.spin (T.spin (T.spin a)))
    rw [startAt,prev_spin ha.spin.spin,prev_spin ha.spin]
    refine ⟨⟨?_,u.1.right.1⟩,u.next2,u.next⟩
    rw [spin_val ha.spin.spin,spin_val ha.spin,spin_val ha];exact u.1.free.1
  · change ∀ m, 0<m -> m<3 -> _
    intro m hm h
    rcases (show m=1 ∨ m=2 by omega) with rfl|rfl
    · change ¬T.startAt B (T.spin a)
      rw [startAt,prev_spin ha];exact fun k => k.2.1 u
    · change ¬T.startAt B (T.spin (T.spin a))
      rw [startAt,prev_spin ha.spin,prev_spin ha];exact fun k => k.2.2 u

theorem tile_exists (ha : T.ok a) (t : T.Best) (f : T.Avoids L) (p : T.startAt B a) :
    ∃ e, T.TileAt L B a e := by
  by_cases u : T.merged B a
  · exact ⟨_,rim_tile ha t f u⟩
  by_cases v : T.val (T.spin a).rev=4
  · exact ⟨_,pair_tile ha t f p v u⟩
  exact ⟨_,plain_tile ha t f p v u⟩
end


end Net
end Crown.Frame
