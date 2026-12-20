import Crown.Net

/-! Both the frame and the binary potentials have a single value
at each vertex, up to the step action of the vertex color. -/
namespace Crown.Frame
open List Col
open Class12 (D Row Rows Paint par par_perm Integral Exact roll roll_perm
  Motion Rotates Rotations on_set injective_on map_extends nodup_cons_parts
  row_sub allperm par_point par_map par_xor par_agree)
variable {d : Job} {F : Frame d} {u : F.Names} {P Q : Rows} {r s : Row} {n : Int}

namespace Net
variable {T : Net F} {i j : D}

theorem mem (h : r ∈ T.Z) (a : i ∈ r) : i ∈ T.E :=
  T.rot.vertices.subset (row_sub h a)

theorem in_vertex (e : i ∈ T.E) : ∃ r ∈ T.Z, i ∈ r :=
  mem_flatten.mp (T.rot.vertices.symm.subset e)

theorem pe (e : i ∈ T.E) : T.p i ∈ T.E := on_set T.rot.pp e
theorem qe (e : i ∈ T.E) : T.q i ∈ T.E := on_set T.rot.pq e
theorem ve (e : i ∈ T.E) : T.v i ∈ T.E := on_set T.rot.pv e

theorem pv (e : i ∈ T.E) : T.p (T.v i) = T.q i := T.rot.link _ e
theorem pv_mem (h : r ∈ T.Z) (a : i ∈ r) : T.v i ∈ r :=
  on_set ((T.rot.vert _ h).symm ▸ roll_perm r) a
theorem same_stop (e : i ∈ T.E) : T.stop (T.v i) = T.stop i := by
  rw [<-(basic (ve e)).2.2.1,pv e,(other e).2.2.1]

theorem paint (h : r ∈ T.Z) (a : i ∈ r) (b : j ∈ r) :
    T.stop j = T.stop i :=
  propagate (T.rot.vert _ h) (p:=fun k => T.stop k = T.stop i)
    (fun _ m k => (same_stop (mem h m)).trans k) a rfl j b

theorem incoming (h : T.stop i = T.stop j) :
    T.start i = T.start j := by
  have k := congrArg pred h
  simpa only [stop,pred_succ] using k

theorem unequal (e : i ∈ T.E) : T.a i ≠ T.b i := by
  obtain ⟨p,hp,ep⟩ := mem_flatten.mp e
  obtain ⟨q,hq,eq⟩ := mem_flatten.mp (T.m.pair.subset e)
  rw [T.ca p hp i ep,T.cb q hq i eq]
  exact T.m.reduced T.hf hp hq ep eq

def delta (T : Net F) (i : D) :=
  entry d (T.b i) (T.stop i) - entry d (T.a (T.v i)) (T.stop i)

theorem jump (e : i ∈ T.E) :
    F.go (T.pt i) (T.stop i) (T.delta i) = T.pt (T.v i) := by
  have k := (basic (ve e)).2.2.2
  rw [pv e,same_stop e,(other e).2.2.2] at k
  rw [delta,Int.sub_eq_add_neg,<-F.add,k,F.add,Int.add_right_neg,F.zero]

theorem at_stop (h : r ∈ T.Z) (a : i ∈ r) (b : j ∈ r) :
    ∃ t, F.go (T.pt i) (T.stop i) t = T.pt j := by
  refine propagate (T.rot.vert _ h) (p:=fun k => ∃ t, F.go (T.pt i) (T.stop i) t = T.pt k)
    ?_ a ⟨0,F.zero _ _⟩ _ b
  intro k m t
  obtain ⟨z,hz⟩ := t
  exact ⟨z + T.delta k,by rw [<-F.add,hz,<-paint h a m,jump (mem h m)]⟩

theorem at_start (h : s ∈ T.Z) (a : i ∈ s) (b : j ∈ s) :
    ∃ t, F.go (T.pt (T.p i)) (T.start (T.p i)) t = T.pt (T.p j) := by
  obtain ⟨u,g⟩ := at_stop h a b
  have m := mem h a
  have k := mem h b
  rw [(basic m).2.2.2,(basic m).2.2.1,(basic k).2.2.2,paint h a b]
  refine ⟨(-entry d (T.a i) (T.stop i) + u + entry d (T.a j) (T.stop i)),?_⟩
  rw [F.add,<-Int.add_assoc,<-Int.add_assoc,Int.add_right_neg,Int.zero_add,<-F.add,g]

theorem period (h : r ∈ T.Z) (a : i ∈ r) :
    (r.map T.delta).sum = 0 ∨
      (if d=.C1 then 228 else 52) <= (r.map T.delta).sum.natAbs := by
  apply T.hf.short (T.pt i) (T.stop i)
  apply ring_sum (g:=T.pt) (T.rot.vert _ h) _ a
  intro j b
  rw [<-paint h a b,jump (mem h b)]

theorem locked (h : r ∈ T.Z) (a : i ∈ r) (b : j ∈ r) :
    Locked T.P T.Q (T.p i) (T.p j) := by
  intro X V p q
  apply Eq.symm
  refine propagate (T.rot.vert _ h) (p:=fun k => V (T.p k) = V (T.p i)) ?_ a rfl _ b
  intro k f t
  have e := mem h f
  rw [pv e]
  exact (Class12.val_next T.rot.neg q k (T.m.pair.subset e)).trans
    ((Class12.val_next T.rot.pos p k e).symm.trans t)

theorem simple (r0 : r ∈ T.Z) (r1 : i ∈ r) (r2 : j ∈ r)
    (s0 : s ∈ T.Z) {l m : D} (s1 : l ∈ s) (s2 : m ∈ s)
    (a : T.p l = i) (b : T.p m = j) : i=j := by
  have e := mem r0 r1
  have f := mem r0 r2
  have u1 := locked s0 s1 s2
  have u2 := locked r0 r1 r2
  have v1 := at_start s0 s1 s2
  have v2 := at_stop r0 r1 r2
  rw [a,b] at u1 v1
  obtain ⟨t,ht⟩ := v1
  obtain ⟨w,hw⟩ := v2
  have ne : T.start i ≠ T.stop i := by unfold stop; cases T.start i <;> decide
  have eq := T.hf.different _ _ _ _ _ ne (ht.trans hw.symm)
  have m0 : T.u i = T.u j := Prod.ext (incoming (paint r0 r2 r1)) (eq.symm.trans ht)
  apply T.m.unique e f m0 u1
  intro X p q
  obtain ⟨V,hp,hq⟩ := T.m.plan X p q
  have t := u2 X V hp hq
  rw [Class12.val_next T.rot.pos hp _ e,Class12.val_next T.rot.pos hp _ f,
    u1 X V hp hq] at t
  cases y : V j <;> rw [y] at t <;> simpa using t

end Net
end Crown.Frame
