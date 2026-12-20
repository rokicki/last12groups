import Crown.SmallCases

namespace Crown.Frame
open List Col
open Class12 (D Row Rows Paint par par_perm Integral Exact roll roll_perm
  Motion Rotates Rotations on_set injective_on map_extends nodup_cons_parts
  row_sub allperm par_point par_map par_xor par_agree)
variable {d : Job} {F : Frame d} {u : F.Names} {P Q : Rows} {r s : Row} {n : Int}

namespace One
open Net (hit)


theorem min_list {α : Type} (p : α -> Prop) (f : α -> Nat)
    {l : List α} (t : ∃ a ∈ l, p a) :
    ∃ a ∈ l, p a ∧ ∀ b ∈ l, p b -> f a ≤ f b := by
  induction l with
  | nil => simp at t
  | cons u l ih =>
    by_cases e : ∃ a ∈ l, p a
    · obtain ⟨a,m,y,h⟩ := ih e
      by_cases v : p u ∧ f u < f a
      · refine ⟨_,mem_cons_self,v.1,?_⟩
        rw [forall_mem_cons]
        exact ⟨fun _ => Nat.le_refl _,fun b w q => Nat.le_trans (Nat.le_of_lt v.2) (h _ w q)⟩
      refine ⟨a,mem_cons_of_mem _ m,y,?_⟩
      rw [forall_mem_cons]
      exact ⟨fun k => Nat.le_of_not_gt (fun r => v ⟨k,r⟩),h⟩
    obtain ⟨a,m,y⟩ := t
    rcases mem_cons.mp m with rfl|m
    · refine ⟨_,mem_cons_self,y,?_⟩
      rw [forall_mem_cons]
      exact ⟨fun _ => Nat.le_refl _,fun b w q => (e ⟨b,w,q⟩).elim⟩
    exact (e ⟨_,m,y⟩).elim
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

variable {L : Bans} {B : Book}

theorem place_shape (ha : T.ok a) : (T.place a).required ↔ T.val a.rev≠4 ∧
    ¬((T.offer a.rev=.one .o ∧ T.offer a=same (T.base a)) ∨
    (T.offer a=.one .o ∧ T.offer a.rev=same (T.base a))) := by
  rw [Place.required,show (T.place a).slot=T.sock a from rfl,current ha]
  simp only [Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,beq_iff_eq,
    Bool.or_eq_true,place]

theorem after_paid (ha : T.ok a) (k : T.merged B a) :
    ¬(T.place (T.spin a)).required ∧ ¬(T.place (T.spin (T.spin a))).required := by
  have u := k.1.form
  simp only [shape,Bool.and_eq_true,beq_iff_eq] at u
  rw [place_shape ha.spin,place_shape ha.spin.spin,spin_base ha.spin,spin_base ha,
    offer_across ha.spin,offer_across ha]
  constructor
  · intro h
    exact h.2 (Or.inl ⟨by simpa [h.1] using u.1.1.2,u.1.2⟩)
  · intro h
    exact h.2 (Or.inr ⟨by simpa [h.1] using u.2,u.1.2⟩)

theorem required_start (ha : T.ok a) (v : T.val a≠4)
    (r : (T.place a).required) (B : Book) : T.startAt B a := by
  refine ⟨⟨v,((place_shape ha).mp r).1⟩,fun e => (after_paid ha.prev e).1 ?_,
    fun e => (after_paid ha.prev.prev e).2 ?_⟩
  · rwa [spin_prev ha]
  · rwa [spin_prev ha.prev,spin_prev ha]

theorem place_walk (ha : T.ok a) (n : Nat) :
    walk Place.next (T.place a) n=(walk T.spin a n).map T.place := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => rw [walk,walk,map_cons,<-place_spin ha,ih ha.spin]

theorem small_root (ha : T.ok a) (v : T.val a≠4) (B : Book) :
    ∃ b, T.ok b ∧ T.home b=T.home a ∧ T.startAt B b ∧ (T.place b).chosen := by
  obtain ⟨b,hb,j,r⟩ := start_exists ha v B
  obtain ⟨c,g,s,w⟩ := min_list (T.startAt B) (fun i => (T.place i).rank)
    ⟨b,(member ha hb).mpr j,r⟩
  obtain ⟨hc,q⟩ := on_ring ha g
  refine ⟨c,hc,q,s,?_⟩
  rw [Place.chosen,show (T.place c).w.length=T.val c from star_len _ _,
    place_walk hc,all_eq_true]
  intro p m
  obtain ⟨d,t,rfl⟩ := mem_map.mp m
  obtain ⟨hd,y⟩ := on_ring hc t
  rw [Bool.or_eq_true]
  by_cases z : (T.place d).required
  · exact Or.inr (decide_eq_true (w _ ((member ha hd).mpr (y.trans q))
      (required_start hd (by rw [val,y,q];exact v) z B)))
  exact Or.inl (by simp [z])
end


end Net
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


variable {L : Bans} {B : Book}

theorem small_tests (ha : T.ok a) (k : T.free a) (u : T.val a≤10)
    (e : allSmall B L) :
    covered B (T.listAt L a) ∧
    ((T.place a).chosen -> circuits B (catalog .C1) L (T.place a)) := by
  rw [list_at ha]
  have y := ha.size
  have j : T.val a = 2*(T.home a).length := rfl
  have s := star_mem ha (by change T.val a<92;omega)
  rw [stars,ite_eq_right k.1] at s
  refine checked_short e ?_ ?_ ?_
  · rw [show (T.place a).w.length=T.val a from star_len _ _]
    have r := k.1
    simp;omega
  · rw [show (T.place a).w.length=T.val a from star_len _ _];exact s
  · rw [show (T.place a).slot=T.sock a from rfl,current ha];simp [k.2]

def affordable (T : Net F) (B : Book) (a : Ray) :=
  ((T.fan (T.home a)).map (T.spend B)).sum ≤ ((T.val a:Int)-6)*scale

theorem small_bound (ha : T.ok a) (v : T.val a≠4) (u : T.val a≤10)
    (t : T.Best) (f : T.Avoids L) (e : allSmall B L) : T.affordable B a := by
  obtain ⟨b,hb,y,p,q⟩ := small_root ha v B
  have h := circuit_limit hb p t f ((small_tests hb p.1 (by rw [val,y];exact u) e).2 q)
  rw [val,y] at h
  exact h
end


end Net
end Crown.Frame
