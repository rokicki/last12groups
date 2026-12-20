import Crown.Four

/-! Kind D can be tested at any spoke, in either direction. -/
namespace Crown.Frame
open List Col
open Class12 (D Row Rows Paint par par_perm Integral Exact roll roll_perm
  Motion Rotates Rotations on_set injective_on map_extends nodup_cons_parts
  row_sub allperm par_point par_map par_xor par_agree)
variable {d : Job} {F : Frame d} {u : F.Names} {P Q : Rows} {r s : Row} {n : Int}

namespace Net
variable {T : Net F} {i j : D}
variable {a b c : Ray}

def kind (T : Net F) (a : Ray) : Prop :=
  T.ink a.rev = mate (T.base a.rev) (mate (T.base a) (T.ink a))

theorem other_column (ha : T.ok a) (s : Ink) :
    mate (T.base (T.side a)) s = mate (T.base a.rev) (mate (T.base a) s) := by
  rw [side_base ha,across]
  cases T.base a <;> cases a.2 <;> cases s <;> rfl

theorem kind_next (ha : T.ok a) (v : T.val a = 4) :
    T.kind (T.spin a) ↔ T.kind a := by
  unfold kind
  rw [across_ink ha,spin_base ha,back_pair ha v,mate_mate]
  change T.ink a = mate (T.base (T.side a)) (T.ink a.rev) ↔ _
  rw [<-other_column ha]
  constructor
  · intro e; rw [e,mate_mate]
  · intro e; rw [e,mate_mate]

theorem kind_same (ha : T.ok a) (hb : T.ok b) (v : T.val a = 4)
    (e : T.home b = T.home a) : T.kind b ↔ T.kind a := by
  obtain ⟨i,lt,rfl⟩ := relative ha hb e
  clear lt hb e
  induction i with
  | zero => rfl
  | succ i ih =>
    have k : T.val (T.ray a i) = 4 := (congrArg deg (ha.loc i)).trans v
    exact (kind_next (ha.adv i) k).trans ih

theorem kind_other (_ha : T.ok a) : T.kind a.rev ↔ T.kind a := by
  unfold kind
  rw [Ray.rev_rev]
  constructor
  · intro e; rw [e,mate_mate,mate_mate]
  · intro e; rw [e,mate_mate,mate_mate]

theorem either_kind (ha : T.ok a) (v : T.val a = 4) :
    (T.ink a.rev = mate (T.base a.rev) (T.ink a)) ↔ ¬ T.kind a := by
  constructor
  · intro e k
    unfold kind at k
    exact mate_diff _ _ (mate_inj (k.symm.trans e))
  · exact fun k => (gap ha v).resolve_right k

theorem two_small (ha : T.ok a) (p : T.val a = 4) (q : T.val a.rev = 4) :
    T.kind a := by
  by_cases k : T.kind a
  · exact k
  have h := (either_kind ha p).mpr k
  have g := (either_kind ha.rev q).mpr (mt (kind_other ha).mp k)
  rw [Ray.rev_rev,h,mate_comm,<-other_column ha] at g
  exact (mate_diff _ _ g.symm).elim

def Can (T : Net F) (r : Row) : Prop :=
  deg r = 4 ∧ ∀ a ∈ T.fan r, T.kind a

theorem can_iff (ha : T.ok a) :
    T.Can (T.home a) ↔ T.val a = 4 ∧ T.kind a := by
  constructor
  · intro h; exact ⟨h.1,h.2 _ ha.here.2⟩
  · rintro ⟨v,k⟩
    exact ⟨v,fun b m => (kind_same ha (fan_ok ha.here.1 m) v (origin ha.here.1 m)).mpr k⟩

end Net
end Crown.Frame
