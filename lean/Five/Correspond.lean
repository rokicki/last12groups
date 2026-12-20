import Five.Chips
/-! Transport the tree through the two choices of orientation and
the change of edge numbers. -/
namespace Crown.Frame
open List Col
open Class12 (D Row Rows Paint par par_perm Integral Exact roll roll_perm
  Motion Rotates Rotations on_set injective_on map_extends nodup_cons_parts
  row_sub allperm par_point par_map par_xor par_agree)
variable {d : Job} {F : Frame d} {u : F.Names} {P Q : Rows} {r s : Row} {n : Int}

variable {A B : Rows} {x y : Row} {f : D → D}

namespace Branch
variable {v w : F.Names} {p q t : Branch} {L : List Branch}

def duo (p : Branch) (f : D → D) (q : Branch) : Duo :=
  if q.real.pos = p.real.pos then ⟨q.real.line,q.copy.line.map f⟩
  else ⟨q.copy.line.map f,q.real.line⟩

structure Place (u v w : F.Names) (P Q A B : Rows) (f : D → D) (p : Branch) (L : List Branch) : Prop where
  valid : ∀ q ∈ p::L, lawful u v P Q A B q
  paired : ∀ q ∈ p::L, agree u v q ∧ same q p
  real_id : ∀ i ∈ P.flatten, w i = u i
  copy_id : ∀ i, w (f i) = v i
  face : ∀ r ∈ P, F.Face u r
  other : ∀ r ∈ Q, F.Face u r
  perm : P.flatten.Perm Q.flatten

namespace Place

variable (g : Place u v w P Q A B f p L)
include g

theorem here (hq : q ∈ p::L) (i) (hi : i ∈ q.real.line) : w i = u i := by
  apply g.real_id
  have k := (g.valid _ hq).1.1
  unfold signedRows at k
  split at k
  · exact row_sub k hi
  · exact g.perm.symm.subset (row_sub k hi)

theorem images (hq : q ∈ p::L) :
    q.real.line.map w = q.copy.line.map v ∧ (q.copy.line.map f).map w = q.copy.line.map v := by
  refine ⟨(map_inj_left.mpr (g.here hq)).trans (g.paired q hq).1,?_⟩
  rw [map_map]
  exact map_inj_left.mpr (fun i _ => g.copy_id i)

theorem sig (hq : q ∈ p::L) : Duo.sig w (duo p f q) = q.copy.line.map v := by
  unfold Duo.sig duo
  split
  · exact (g.images hq).1
  · exact (g.images hq).2

theorem fits (hq : q ∈ p::L) :
    Duo.fits w (signedRows P Q p.real.pos ++ (signedRows A B (!p.copy.pos)).map (map f))
      (signedRows P Q (!p.real.pos) ++ (signedRows A B p.copy.pos).map (map f)) (duo p f q) := by
  have l := (g.valid q hq).1.1
  have r := (g.valid q hq).2.1.1
  have eq := (g.paired q hq).2
  unfold same at eq
  have e := (g.images hq).1.trans (g.images hq).2.symm
  by_cases h : q.real.pos = p.real.pos
  · have h' : q.copy.pos = p.copy.pos := beq_iff_eq.mp (eq.symm.trans (beq_iff_eq.mpr h))
    rw [h] at l
    rw [h'] at r
    rw [duo,ite_eq_left h]
    exact ⟨mem_append_left _ l,mem_append_right _ (mem_map_of_mem r),e⟩
  · have h' : q.copy.pos ≠ p.copy.pos := fun i => h (beq_iff_eq.mp (eq.trans (beq_iff_eq.mpr i)))
    have opp : ∀ a b : Bool, a ≠ b → a = !b := by decide
    rw [opp _ _ h] at l
    rw [opp _ _ h'] at r
    rw [duo,ite_eq_right h]
    exact ⟨mem_append_right _ (mem_map_of_mem r),mem_append_left _ l,e.symm⟩

theorem links (hq : q ∈ p::L) (ht : t ∈ p::L) (e : follows u v q t) :
    Duo.cross w (duo p f q) (duo p f t) := by
  have m : F.Face u t.real.line := by
    have k := (g.valid _ ht).1.1
    unfold signedRows at k
    split at k
    · exact g.face _ k
    · exact g.other _ k
  obtain ⟨i,h,k,j,l,r,z⟩ := e.joint m (g.paired t ht).1
  have a : w i = w (f j) := by rw [g.here hq _ h,g.copy_id,z]
  obtain ⟨_,⟨s,_⟩,_⟩ := e
  by_cases d : q.real.pos = p.real.pos
  · have b : t.real.pos ≠ p.real.pos := fun b => absurd (b.trans d.symm)
      (by rw [s];cases t.real.pos <;> decide)
    rw [duo,duo,ite_eq_left d,ite_eq_right b]
    exact ⟨i,h,k,f j,mem_map_of_mem l,mem_map_of_mem r,a⟩
  · have b : t.real.pos = p.real.pos := by
      rw [s] at d
      revert d
      cases t.real.pos <;> cases p.real.pos <;> decide
    rw [duo,duo,ite_eq_right d,ite_eq_left b]
    exact ⟨f j,mem_map_of_mem l,mem_map_of_mem r,i,h,k,a.symm⟩

end Place

theorem span.duos {K : Branch → Prop} {H : Duo → Prop}
    (e : span u v K L)
    (first : ∀ q ∈ L, K q → H (duo p f q))
    (step : ∀ q ∈ L, ∀ t ∈ L, follows u v q t → Duo.cross w (duo p f q) (duo p f t)) :
    Duo.Linked w H (L.map (duo p f)) := by
  induction L generalizing K H with
  | nil => trivial
  | cons q L ih =>
    rw [span] at e
    rw [map_cons,Duo.Linked]
    refine ⟨first q mem_cons_self e.1,ih e.2 ?_
      (fun _ ha _ hb => step _ (mem_cons_of_mem _ ha) _ (mem_cons_of_mem _ hb))⟩
    intro b hb
    exact Or.imp (first b (mem_cons_of_mem _ hb))
      (step b (mem_cons_of_mem _ hb) q mem_cons_self)

end Branch
end Crown.Frame
