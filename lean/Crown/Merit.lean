import Crown.Options
/-! Tie breaks by degrees. A tag may describe several vertex cycles.
Use the number of incoming edges at degrees at most 4, 6, 8, in
that order. Refining tags can only increase each of these counts. -/
namespace Crown.Frame
open List Col
open Class12 (D Row Rows Paint par par_perm Integral Exact roll roll_perm
  Motion Rotates Rotations on_set injective_on map_extends nodup_cons_parts
  row_sub allperm par_point par_map par_xor par_agree)
variable {d : Job} {F : Frame d} {u : F.Names} {P Q : Rows} {r s : Row} {n : Int}

variable {A B C : Rows} {k : Nat}

def fits (A : Rows) (k : Nat) (r : Row) := decide (A.count r ≤ k)
def low (A : Rows) (k : Nat) := A.countP (fits A k)
def Better (A B : Rows) :=
  low A 2 < low B 2 ∨ (low A 2 = low B 2 ∧
    (low A 3 < low B 3 ∨ (low A 3 = low B 3 ∧ low A 4 < low B 4)))

theorem low_bound (A : Rows) (k : Nat) : low A k ≤ A.length := countP_le_length

theorem low_perm (h : A.Perm B) (k : Nat) : low A k = low B k := by
  unfold low
  rw [h.countP_eq]
  exact countP_congr (by intro r _;rw [fits,fits,h.count_eq])

theorem better_end (e : Better A B) (h : ∀ k, low B k ≤ low C k) : Better A C := by
  have := h 2
  have := h 3
  have := h 4
  unfold Better at *
  omega

theorem better_perm (h : A.Perm P) (g : B.Perm Q) : Better A B ↔ Better P Q := by
  simp only [Better,low_perm h,low_perm g]

theorem count_more {α : Type} {f g : α -> Bool} {l : List α}
    (h : ∀ i ∈ l, f i = true -> g i = true) : l.countP f ≤ l.countP g := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons i l ih =>
    rw [forall_mem_cons] at h
    have k := ih h.2
    have e := h.1
    rw [countP_cons,countP_cons]
    revert e
    cases f i <;> cases g i <;> simp <;> omega

theorem refine_tags {a b : D -> Row} {L : Row}
    (h : ∀ i ∈ L, ∀ j ∈ L, a i = a j -> b i = b j) (k : Nat) :
    low (L.map b) k ≤ low (L.map a) k := by
  unfold low
  rw [countP_map,countP_map]
  apply count_more
  intro i m
  simp only [Function.comp_apply,fits,decide_eq_true_eq]
  apply Nat.le_trans
  rw [count_eq_countP,count_eq_countP,countP_map,countP_map]
  apply count_more
  intro j l
  simpa using h j l i m

def Tagged (P Q : Rows) (tail head : D -> Row) : Prop :=
  ∀ r ∈ P ++ Q, r.map head = roll (r.map tail)

namespace Net
variable {T : Net F} {i j : D}
noncomputable section
def toRow (T : Net F) (i : D) := T.home (ins i)
def fromRow (T : Net F) (i : D) := T.home (outs i)
def bag (T : Net F) := T.E.map T.toRow
def Best (T : Net F) : Prop := ∀ U : Net F, ¬ Better T.bag U.bag

theorem to_in (h : i ∈ T.E) : T.toRow i ∈ T.Z :=
  (ok.here (a:=ins i) h).1

theorem arrives (h : i ∈ T.E) : i ∈ T.toRow i :=
  in_fan.mp (ok.here (a:=ins i) h).2

theorem to_eq (h : r ∈ T.Z) (m : i ∈ r) : T.toRow i = r :=
  origin h (in_fan.mpr m)

theorem from_in (h : i ∈ T.E) : T.fromRow i ∈ T.Z :=
  (ok.here (a:=outs i) h).1

theorem from_p (h : i ∈ T.E) : T.fromRow (T.p i) = T.toRow i :=
  origin (to_in h) ((out_fan (to_in h)).mpr ⟨i,arrives h,rfl⟩)

theorem from_q (h : i ∈ T.E) : T.fromRow (T.q i) = T.toRow i :=
  spin_home (a:=ins i) h

theorem tags (T : Net F) : Tagged T.P T.Q T.fromRow T.toRow := by
  intro r h
  rw [Class12.roll_map]
  rcases mem_append.mp h with k|k
  · rw [<-T.rot.pos _ k,map_map]
    exact map_inj_left.mpr (fun _ m => (from_p (row_sub k m)).symm)
  · rw [<-T.rot.neg _ k,map_map]
    exact map_inj_left.mpr (fun _ m => (from_q (T.m.pair.symm.subset (row_sub k m))).symm)

theorem tagged {tail head : D -> Row} (T : Net F) (h : Tagged T.P T.Q tail head)
    (k : Nat) : low (T.E.map head) k ≤ low T.bag k := by
  have e (i) (hi : i ∈ T.E) : head i = tail (T.p i) ∧ head i = tail (T.q i) := by
    obtain ⟨p,u,t⟩ := mem_flatten.mp hi
    obtain ⟨q,v,w⟩ := mem_flatten.mp (T.m.pair.subset hi)
    have a := h _ (mem_append_left _ u)
    have b := h _ (mem_append_right _ v)
    rw [Class12.roll_map,<-T.rot.pos _ u,map_map] at a
    rw [Class12.roll_map,<-T.rot.neg _ v,map_map] at b
    exact ⟨map_inj_left.mp a _ t,map_inj_left.mp b _ w⟩
  apply refine_tags
  intro i hi j hj z
  apply Eq.symm
  have s := to_in hi
  refine propagate (T.rot.vert _ s) (p:=fun l => head l = head i) ?_ (arrives hi) rfl j
    (z.symm ▸ arrives hj)
  intro l m b
  have g := mem s m
  rw [(e _ (ve g)).1,pv g,<-(e _ g).2,b]
end

end Net
end Crown.Frame
