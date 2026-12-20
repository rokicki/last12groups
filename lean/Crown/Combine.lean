import Crown.Near
/-! Consistent readings at adjacent centers extend to a single choice of flips. -/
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
open Classical

namespace Pick
variable {S V W : Pick T}

def Along (S V : Pick T) (a : Ray) :=
  S.label a = V.label a ∧ S.label a.rev = V.label a.rev

def Around (S V : Pick T) (r : Row) :=
  ∀ a, T.ok a -> T.home a = r -> S.label a = V.label a

theorem Along.reverse (k : S.Along V a) : V.Along S a.rev :=
  ⟨k.2.symm,by rw [Ray.rev_rev];exact k.1.symm⟩

theorem Around.along (k : S.Around V r) (ha : T.ok a) (t : T.home a = r) :
    S.Along V a := by
  refine ⟨k _ ha t,?_⟩
  rw [<-S.label_side ha.rev,<-S.label_side ha.rev.side,
    <-V.label_side ha.rev,<-V.label_side ha.rev.side]
  exact k _ ha.rev.side.side (by rw [next_vertex ha.rev,Ray.rev_rev,t])

theorem around_of (k : ∀ z, z ∈ T.Z -> T.Near z r -> deg z=4 -> (S.which z ↔ V.which z)) :
    S.Around V r := by
  rintro a ha rfl
  have j : ∀ z, T.Touch a z -> (S.which z ↔ V.which z) := by
    intro z h
    have m := h.mem ha
    have l := k _ m (h.near ha)
    exact ⟨fun u => (l (S.can _ m u).1).mp u,fun u => (l (V.can _ m u).1).mpr u⟩
  simp only [label,onRay,j _ (T.touch_at a),j _ (T.touch_far a),j _ (Or.inr (Or.inl rfl) :
    T.Touch a (T.home (T.side a)))]
  by_cases t : V.which (T.home a) <;> by_cases u : V.which (T.home a.rev) <;>
    by_cases w : V.which (T.home (T.side a)) <;> simp [t,u,w]

def join (S V : Pick T) (r : Row) : Pick T := independent T
  (fun z => if T.Near z r then S.which z else V.which z) (by
    intro z m k
    split at k
    · exact S.can _ m k
    · exact V.can _ m k)

theorem join_at (S V : Pick T) (r : Row) : (S.join V r).Around S r := by
  apply around_of
  intro z _ h _
  change (if T.Near z r then S.which z else V.which z) ↔ _
  rw [ite_eq_left h]

theorem join_near (ha : T.ok a) (k : S.Along V a) :
    (S.join V (T.home a)).Around V (T.home a.rev) := by
  apply around_of
  intro z _ h v
  change (if T.Near z (T.home a) then S.which z else V.which z) ↔ _
  split
  next n =>
    rcases common_near ha v n h with y|y
    · exact agree_label S V ha y v k.1
    · exact agree_label S V ha.rev y v k.2
  · rfl

theorem Along.trans (j : S.Along V a) (k : V.Along W a) : S.Along W a :=
  ⟨j.1.trans k.1,j.2.trans k.2⟩

theorem Around.trans (j : S.Around V r) (k : V.Around W r) : S.Around W r :=
  fun a ha h => (j a ha h).trans (k a ha h)

theorem triple_join (g : T.Triple a b c)
    (l : S.Along V a) (m : V.Along W b) (n : W.Along S c) :
    ∃ U : Pick T, U.Around S (T.home a) ∧ U.Around V (T.home b) ∧ U.Around W (T.home c) := by
  let Y := S.join V (T.home a)
  have h : Y.Around S (T.home a) := join_at _ _ _
  have j : Y.Around V (T.home b) := g.neighbor ▸ join_near g.first l
  have p : W.Along Y c := by
    have k := (h.along g.last.rev g.rotate.rotate.neighbor).reverse
    rw [Ray.rev_rev] at k
    exact n.trans k
  have q : W.Along Y b.rev := ((j.along g.middle rfl).trans m).reverse
  refine ⟨W.join Y (T.home c),?_,?_,join_at _ _ _⟩
  · have k := join_near g.last p
    rw [g.rotate.rotate.neighbor] at k
    exact k.trans h
  · have k := join_near g.middle.rev q
    rw [g.rotate.neighbor,Ray.rev_rev] at k
    exact k.trans j
end Pick
end


end Net
end Crown.Frame
