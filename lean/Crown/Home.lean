import Crown.Fan

/-! Each ray determines a unique origin. Two origins determine at most one ray. -/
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
def home (T : Net F) (a : Ray) : Row := by
  classical
  exact if h : T.ok a then h.fan.choose else []

def val (T : Net F) (a : Ray) := deg (T.home a)

def col (T : Net F) (r : Row) := T.stop (r.headD default)

theorem ok.here (h : T.ok a) : T.home a ∈ T.Z ∧ a ∈ T.fan (T.home a) := by
  classical
  rw [home,dite_eq_left h]
  exact h.fan.choose_spec

theorem origin (h : r ∈ T.Z) (m : a ∈ T.fan r) : T.home a = r :=
  let k := (fan_ok h m).here
  unique_fan k.1 h k.2 m

theorem from_home (h : T.ok a) (e : T.home a = r) : a ∈ T.fan r :=
  e ▸ h.here.2

theorem spin_stays (h : r ∈ T.Z) (m : a ∈ T.fan r) : T.spin a ∈ T.fan r :=
  (roll_perm _).subset ((fan_rotate h) ▸ mem_map_of_mem m : T.spin a ∈ roll (T.fan r))

theorem spin_home (h : T.ok a) : T.home (T.spin a) = T.home a :=
  origin h.here.1 (spin_stays h.here.1 h.here.2)

theorem spin_val (h : T.ok a) : T.val (T.spin a) = T.val a :=
  congrArg deg (spin_home h)

theorem base_col (h : r ∈ T.Z) (m : a ∈ T.fan r) : T.base a = T.col r := by
  have y := T.rot.full _ h
  have k : r.headD default ∈ r := by cases r <;> simp_all
  obtain ⟨i,_|_⟩ := a
  · exact paint h k (in_fan.mp m)
  · obtain ⟨j,t,rfl⟩ := (out_fan h).mp m
    exact (basic (mem h t)).2.2.1.trans (paint h k t)

theorem home_color (h : T.ok a) : T.col (T.home a) = T.base a :=
  (base_col h.here.1 h.here.2).symm

theorem same_origin (ha : T.ok a) (hb : T.ok b)
    (t : T.home a = T.home b) : T.base a = T.base b := by
  rw [<-home_color ha,t,home_color hb]

theorem heads (ha : T.ok a) (hb : T.ok b)
    (t : T.home a = T.home b) (w : T.home a.rev = T.home b.rev) : a.2 = b.2 := by
  have s := same_origin ha.rev hb.rev w
  rw [across,across,same_origin ha hb t] at s
  revert s
  cases T.base b <;> cases a.2 <;> cases b.2 <;> decide

theorem simple_at (e : i ∈ T.E) (f : j ∈ T.E)
    (t : T.home (ins i) = T.home (ins j))
    (w : T.home (outs i) = T.home (outs j)) : i=j := by
  have a : T.ok (ins i) := e
  have b : T.ok (ins j) := f
  have c : T.ok (outs i) := e
  have g : T.ok (outs j) := f
  have r := b.here.1
  have s := g.here.1
  obtain ⟨l,h,k⟩ := (out_fan s).mp (from_home c w)
  obtain ⟨m,u,v⟩ := (out_fan s).mp g.here.2
  exact simple r (in_fan.mp (from_home a t)) (in_fan.mp b.here.2) s h u k v

theorem determined (ha : T.ok a) (hb : T.ok b)
    (t : T.home a = T.home b) (w : T.home a.rev = T.home b.rev) : a=b := by
  have c := heads ha hb t w
  obtain ⟨i,l⟩ := a
  obtain ⟨j,m⟩ := b
  change l=m at c
  subst m
  cases l
  · exact congrArg ins (simple_at ha hb t w)
  · exact congrArg outs (simple_at ha hb w t)

theorem ok.size (ha : T.ok a) : 4 ≤ T.val a := four ha.here.1

theorem next_vertex (ha : T.ok a) : T.home (T.side (T.side a)) = T.home a.rev := by
  have h := spin_home ha.side.side
  rw [<-rev_side,third ha] at h
  exact h.symm

end

end Net
end Crown.Frame
