import Crown.Changed
/-! An alternative name for the origin of each ray can only
overestimate degrees when it is constant around vertex cycles. -/
namespace Crown.Frame
open List Col
open Class12 (D Row Rows Paint par par_perm Integral Exact roll roll_perm
  Motion Rotates Rotations on_set injective_on map_extends nodup_cons_parts
  row_sub allperm par_point par_map par_xor par_agree)
variable {d : Job} {F : Frame d} {u : F.Names} {P Q : Rows} {r s : Row} {n : Int}

namespace Net
variable {T : Net F} {i j : D}
variable {a b c : Ray}

open Tile Loop
variable {A B : List Tile} {t : Tile}
variable {X V : Paint} {π : Ray -> Ray}

variable {L M : Loop} {k : Nat} {U : Net F}

variable {lab : Ray -> Row}

def VertexNames (T : Net F) (lab : Ray -> Row) :=
  ∀ a, T.ok a -> lab (T.spin a) = lab a

theorem VertexNames.same (h : T.VertexNames lab) (ha : T.ok a) (hb : T.ok b)
    (p : T.home a = T.home b) : lab a = lab b :=
  propagate (fan_rotate hb.here.1) (p:=fun c => lab c = lab b)
    (fun _i m t => (h _ (fan_ok hb.here.1 m)).trans t) hb.here.2 rfl _ (from_home ha p)

theorem VertexNames.upper (h : T.VertexNames lab) (ha : T.ok a) :
    T.val a ≤ (T.rays.map lab).count (lab a) := by
  rw [val,<-heap_count ha.here.1,heap,count_eq_countP,count_eq_countP,
    countP_map,countP_map]
  apply count_more
  intro b k
  simpa using h.same (in_rays.mp k) ha

theorem VertexNames.counts (h : T.VertexNames lab) (n : Nat) :
    low (T.rays.map lab) n ≤ low T.heap n := by
  rw [low,heap,low,countP_map,countP_map]
  apply count_more
  intro a k
  have u := in_rays.mp k
  simp only [Function.comp_apply,fits,decide_eq_true_eq]
  change (T.rays.map lab).count (lab a) ≤ n -> T.heap.count (T.home a) ≤ n
  rw [heap_count u.here.1]
  exact Nat.le_trans (h.upper u)

theorem Best.bar (h : T.VertexNames lab) (e : U.Best) : ¬ Ahead U.heap (T.rays.map lab) := by
  intro x
  have a := h.counts 4
  have b := h.counts 6
  have c := h.counts 8
  apply e T
  apply ahead_twice
  rw [<-ahead_perm U.heap_bag T.heap_bag]
  unfold Ahead at *
  omega

theorem empty_tag (T : Net F) : [] ∉ T.heap := by
  intro k
  obtain ⟨a,m,e⟩ := mem_map.mp k
  exact T.rot.full _ (in_rays.mp m).here.1 e

theorem ok.ne_empty (ha : T.ok a) : T.home a ≠ [] := T.rot.full _ ha.here.1

namespace Sector
noncomputable section
def merge (T : Net F) (a b c : Ray) :=
  if T.home c = T.home b.rev then T.home a.rev else T.home c
def name (T : Net F) (a b : Ray) (L : Loop) (c : Ray) :=
  if c ∈ a::L then [] else merge T a b c
def splitNames (T : Net F) (a b : Ray) (L : Loop) := T.rays.map (name T a b L)

variable (g : T.Sector a b L)
include g

theorem far : T.home a.rev ≠ T.home b.rev :=
  other_end g.left g.right g.same (by rintro rfl;exact g.out mem_cons_self)

theorem mark {U : Net F} (t : T.Changed U (exchange a b)) :
    U.VertexNames (name T a b L) := by
  intro c h
  have v := (g.same_ok t).mp h
  simp only [g.new_turn t v,name,g.stays v]
  have p : ∀ j, merge T a b (exchange a b j) = merge T a b j :=
    exchange_preserves (f:=merge T a b) (by simp [merge,g.far])
  have q : ∀ j, merge T a b (exchange a b j).rev = merge T a b j.rev :=
    exchange_preserves (f:=fun r => merge T a b r.rev)
      (by simp only [Ray.rev_rev,merge,g.same])
  have w (i : Ray) (u : T.ok i) : merge T a b (T.side i).rev = merge T a b i := by
    rw [rev_side,merge,merge,spin_home u]
  rw [exchangedSpin,q,w _ (g.good _ v),p]

theorem bound (t : T.Changed U (exchange a b)) (ha : T.ok c) :
    U.val c ≤ (splitNames T a b L).count (name T a b L c) := by
  have h := (g.mark t).upper ((g.same_ok t).mpr ha)
  rwa [((g.same_rays t).map (name T a b L)).count_eq] at h

theorem prohibit (t : T.Changed U (exchange a b)) (p : T.Best) :
    ¬ Ahead T.heap (splitNames T a b L) := by
  have h := Best.bar (g.mark t) p
  exact mt (ahead_perm (Perm.refl _) ((g.same_rays t).map _)).mpr h
end

end Sector

end Net
end Crown.Frame
