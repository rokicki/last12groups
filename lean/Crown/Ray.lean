import Crown.Degree

/-! A ray has a base vertex. True means that the edge points out of
the base vertex. spin rotates about this vertex by one triangle.
side moves to the next vertex of the same triangle. -/
namespace Crown.Frame

abbrev Ray := Prod Class12.D Bool

namespace Ray
def rev (a : Ray) : Ray := (a.1,!a.2)
@[simp] theorem rev_rev (a : Ray) : a.rev.rev = a := by simp [rev]
@[simp] theorem rev_snd (a : Ray) : a.rev.2 = !a.2 := rfl
@[simp] theorem rev_fst (a : Ray) : a.rev.1 = a.1 := rfl

theorem rev_bij {a b : Ray} (h : a.rev = b.rev) : a = b := by
  simpa using congrArg rev h
end Ray
end Crown.Frame

namespace Crown.Frame
open List Col
open Class12 (D Row Rows Paint par par_perm Integral Exact roll roll_perm
  Motion Rotates Rotations on_set injective_on map_extends nodup_cons_parts
  row_sub allperm par_point par_map par_xor par_agree)
variable {d : Job} {F : Frame d} {u : F.Names} {P Q : Rows} {r s : Row} {n : Int}

namespace Net
variable {T : Net F} {i j : D}
variable {a b c : Ray}

variable (T)
def ok (a : Ray) := a.1 ∈ T.E
def base (a : Ray) := if a.2 then T.start a.1 else T.stop a.1
def ink (a : Ray) := if a.2 then T.a a.1 else T.b a.1
def spin (a : Ray) : Ray := (if a.2 then T.p (T.p a.1) else T.q a.1,!a.2)
def side (a : Ray) := (T.spin a).rev
def jumpR (a : Ray) :=
  let n := entry d (T.ink a) (T.base a)
  if a.2 then -n else n
def center (a : Ray) := T.pt a.1

variable {T}
@[simp] theorem rev_ok (a : Ray) : T.ok a.rev ↔ T.ok a := Iff.rfl
theorem ok.rev (h : T.ok a) : T.ok a.rev := h

@[simp] theorem spin_snd (T : Net F) (a : Ray) : (T.spin a).2 = !a.2 := rfl
@[simp] theorem side_snd (T : Net F) (a : Ray) : (T.side a).2 = a.2 := by simp [side]
@[simp] theorem rev_side (T : Net F) (a : Ray) : (T.side a).rev = T.spin a := by simp [side]

theorem ok.spin (h : T.ok a) : T.ok (T.spin a) := by
  change (if a.2 then T.p (T.p a.1) else T.q a.1) ∈ T.E
  split
  · exact pe (pe h)
  · exact qe h
theorem ok.side (h : T.ok a) : T.ok (T.side a) := h.spin

theorem third (h : T.ok a) : T.side (T.side (T.side a)) = a := by
  obtain ⟨i,_|_⟩ := a <;> change i ∈ T.E at h
  · exact congrArg (fun k => (k,false)) (other h).1
  · exact congrArg (fun k => (k,true))
      ((basic (pe (pe (pe h)))).1.trans (basic h).1)

theorem side_inj (ha : T.ok a) (hb : T.ok b) (h : T.side a = T.side b) : a = b := by
  conv => lhs; rw [<-third ha]
  rw [h,third hb]

theorem spin_inj (ha : T.ok a) (hb : T.ok b) (h : T.spin a = T.spin b) : a = b :=
  side_inj ha hb (congrArg Ray.rev h)

theorem spin_pair (e : i ∈ T.E) : T.spin (T.spin (i,false)) = (T.v i,false) := by
  change (T.p (T.p (T.q i)),false) = _
  rw [<-pv e,(basic (ve e)).1]

theorem side_ink (h : T.ok a) : T.ink (T.side a) = T.ink a := by
  obtain ⟨i,_|_⟩ := a <;> change i ∈ T.E at h
  · exact (other h).2.1
  · exact (basic (pe h)).2.1.trans (basic h).2.1

theorem diff_rev (h : T.ok a) : T.ink a ≠ T.ink a.rev := by
  obtain ⟨i,_|_⟩ := a <;> change i ∈ T.E at h
  · exact (unequal h).symm
  · exact unequal h

theorem diff_next (h : T.ok a) : T.ink a ≠ T.ink (T.spin a) := by
  rw [<-side_ink h]
  exact (diff_rev h.spin).symm

theorem spin_base (h : T.ok a) : T.base (T.spin a) = T.base a := by
  obtain ⟨i,_|_⟩ := a <;> change i ∈ T.E at h
  · exact (other h).2.2.1
  · change T.stop (T.p (T.p i)) = T.start i
    rw [<-(basic (pe (pe h))).2.2.1,(basic h).1]

theorem step_ray (h : T.ok a) :
    F.go (T.center a) (T.base a) (T.jumpR a) = T.center (T.spin a) := by
  obtain ⟨i,_|_⟩ := a <;> change i ∈ T.E at h
  · exact (other h).2.2.2.symm
  · change F.go (T.pt i) (T.start i) (-entry d (T.a i) (T.start i)) =
      T.pt (T.p (T.p i))
    have m := (basic (pe (pe h))).2.2
    rw [(basic h).1,(basic (pe h)).2.1,(basic h).2.1] at m
    rw [m.1,m.2,F.add,Int.add_right_neg,F.zero]

theorem across (T : Net F) (a : Ray) :
    T.base a.rev = if a.2 then succ (T.base a) else pred (T.base a) := by
  obtain ⟨i,_|_⟩ := a
  · exact (pred_succ _).symm
  · rfl

theorem base_ne (T : Net F) (a : Ray) : T.base a ≠ T.base a.rev := by
  rw [across]
  cases T.base a <;> cases a.2 <;> decide

theorem side_base (h : T.ok a) :
    T.base (T.side a) = if a.2 then pred (T.base a) else succ (T.base a) := by
  rw [side,across,spin_base h,spin_snd]
  cases a.2 <;> rfl

theorem corner (h : T.ok a) : T.base (T.side (T.side a)) = T.base a.rev := by
  rw [side_base h.side,side_base h,side_snd,across]
  cases a.2 <;> simp

end Net
end Crown.Frame
