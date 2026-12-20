import Crown.Finite
/-! The full cyclic list of rays at each vertex. -/
namespace Crown.Frame
open List Col
open Class12 (D Row Rows Paint par par_perm Integral Exact roll roll_perm
  Motion Rotates Rotations on_set injective_on map_extends nodup_cons_parts
  row_sub allperm par_point par_map par_xor par_agree)
variable {d : Job} {F : Frame d} {u : F.Names} {P Q : Rows} {r s : Row} {n : Int}

namespace Net
variable {T : Net F} {i j : D}
variable {a b c : Ray}

def ins (i : D) : Ray := (i,false)
def outs (i : D) : Ray := (i,true)
def rays (T : Net F) := T.E.map ins ++ T.E.map outs
def fan (T : Net F) (r : Row) := r.flatMap fun i => [ins i,outs (T.q i)]
def fans (T : Net F) := T.Z.map T.fan

theorem rays_nd (T : Net F) : T.rays.Nodup := by
  have nd := T.m.distinct
  rw [rays,nodup_append]
  refine ⟨nd_image nd ?_,nd_image nd ?_,?_⟩
  · exact fun _ _ _ _ h => (Prod.mk.inj h).1
  · exact fun _ _ _ _ h => (Prod.mk.inj h).1
  · simp [ins,outs]

theorem in_rays : a ∈ T.rays ↔ T.ok a := by
  unfold rays ok
  generalize T.E = L
  obtain ⟨i,_|_⟩ := a <;> simp [ins,outs]

theorem fanlen (T : Net F) (r : Row) : (T.fan r).length = deg r := by
  unfold fan deg
  induction r with
  | nil => rfl
  | cons i r ih => simp [ih]; omega

theorem all_fans (T : Net F) : T.fans.flatten.Perm T.rays := by
  unfold fans fan rays
  rw [flat_assoc]
  have v := T.rot.vertices
  refine (flat_pair _ _ _).trans ((v.map ins).append ?_)
  have h := ((v.map T.q).trans T.rot.pq).map outs
  rwa [map_map] at h

theorem fans_nd (T : Net F) : T.fans.flatten.Nodup :=
  T.all_fans.nodup_iff.mpr T.rays_nd

theorem fan_nd (h : r ∈ T.Z) : (T.fan r).Nodup :=
  nd_one (mem_map_of_mem h) T.fans_nd

theorem fan_ok (h : r ∈ T.Z) (m : a ∈ T.fan r) : T.ok a :=
  in_rays.mp (T.all_fans.subset (mem_flatten.mpr ⟨_,mem_map_of_mem h,m⟩))

theorem ok.fan (h : T.ok a) : ∃ r ∈ T.Z, a ∈ T.fan r := by
  obtain ⟨l,t,u⟩ := mem_flatten.mp (T.all_fans.symm.subset (in_rays.mpr h))
  obtain ⟨r,p,rfl⟩ := mem_map.mp t
  exact ⟨r,p,u⟩

theorem in_fan : (ins i) ∈ T.fan r ↔ i ∈ r := by simp [fan,ins,outs]

theorem out_fan (h : r ∈ T.Z) : (outs i) ∈ T.fan r ↔ ∃ j ∈ r, T.p j = i := by
  have a : (r.map T.v).Perm r := (T.rot.vert _ h).symm ▸ roll_perm r
  simp only [fan,mem_flatMap,mem_cons,not_mem_nil,or_false,ins,outs,
    Prod.mk.injEq,reduceCtorEq,and_false,and_true,false_or]
  constructor
  · rintro ⟨k,m,e⟩
    exact ⟨_,pv_mem h m,(pv (mem h m)).trans e.symm⟩
  · rintro ⟨j,m,rfl⟩
    obtain ⟨k,g,rfl⟩ := mem_map.mp (a.symm.subset m)
    exact ⟨k,g,pv (mem h g)⟩

theorem unique_fan (h : r ∈ T.Z) (k : s ∈ T.Z) (m : a ∈ T.fan r)
    (l : a ∈ T.fan s) : r=s := by
  have g := only_one T.fans_nd (mem_map_of_mem h) (mem_map_of_mem k) m l
  have u := T.rot.full r h
  have p := head_mem u
  exact only_one (T.rot.vertices.nodup_iff.mpr T.m.distinct) h k p
    (in_fan.mp (g ▸ in_fan.mpr p : ins (r.head u) ∈ T.fan s))

theorem fan_rotate (h : r ∈ T.Z) : (T.fan r).map T.spin = roll (T.fan r) := by
  let f (i : D) := outs (T.q i)
  let g (i : D) := ins (T.v i)
  have l (s : Row) (m : s ⊆ T.E) :
      (T.fan s).map T.spin = s.flatMap (fun i => [f i,g i]) := by
    induction s with
    | nil => rfl
    | cons i s ih =>
      have e := m (a:=i) mem_cons_self
      change T.spin (i,false) :: T.spin (T.spin (i,false)) :: (T.fan s).map T.spin = _
      rw [spin_pair e,ih (fun _ b => m (mem_cons_of_mem i b))]
      rfl
  rw [l _ (fun _ => mem h)]
  have v := T.rot.vert _ h
  have t (a b : D) (s : Row) (h : (a::s).map T.v = s++[b]) :
      (a::s).flatMap (fun i => [f i,g i]) = f a :: (T.fan s ++ [ins b]) := by
    induction s generalizing a with
    | nil => simp [g,show T.v a = b from (cons.inj h).1,fan]
    | cons j s ih =>
      simp only [map_cons,cons_append,cons.injEq] at h
      change f a :: ins (T.v a) :: (j::s).flatMap _ = _
      rw [ih j h.2,h.1]
      rfl
  cases r with
  | nil => rfl
  | cons i r => exact t i i r v

end Net
end Crown.Frame
