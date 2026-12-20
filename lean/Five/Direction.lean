import Five.MediumRead

/-! Reverse decoding from a signed index. Trying both senses
recovers the actual orientation for either endpoint. -/
namespace Crown.Frame.Sight
open List Col
variable {α : Type} {u v : Nat} {c : Col} {s t : Tone}

open Class12 (roll)


def Wing.light (u : Wing) := !u.heavy || u.high
def Edge.legal (e : Edge) :=
  e.a.light && e.b.light && e.l.light && e.r.light && e.pass
def Edge.atEnd (e : Edge) (h : Bool) := if h then e else e.reverse.tint .z
def Edge.flip (e : Edge) (f : Bool) := if f then e.mirror else e

def frontEdge (D : Book Key) (n : Nat) (h f : Bool) :=
  ((decode D n).flip f).atEnd h

end Crown.Frame.Sight

namespace Crown.Frame
open List Col
open Class12 (D Row Rows Paint par par_perm Integral Exact roll roll_perm
  Motion Rotates Rotations on_set injective_on map_extends nodup_cons_parts
  row_sub allperm par_point par_map par_xor par_agree)
variable {r s : Row}

namespace Net
variable {T : Net five} {i j : D}
variable {a b c : Ray}

noncomputable section
open Classical

open Sight
variable {i0 : Col}
variable {sense : Bool} {axis : Col}

variable {k : Nat} {w : List Nat}

variable {i : Col} {h : Bool} {B : Bans}

variable {C : Registry} {H : Hub} {v u0 : Reader} {l : List Reader} {j : Nat}


theorem viewEnd_light (ha : T.ok a) (axis : Col) (dir : Bool) :
    (T.viewEnd axis dir a).light := by
  rw [Wing.light,viewEnd_high ha]
  change (!decide (10 ≤ T.val a) || decide (8 ≤ T.val a)) = true
  simp;omega

theorem id_facing (ha : T.ok a) :
    ∃ sense, T.identifier a =
      T.edgeView (T.base (oriented a)) sense (oriented a) := by
  have e : (oriented a).2=true := by cases h : a.2 <;> simp [oriented,h]
  have z : T.identifier (oriented a) = T.identifier a := by
    unfold oriented;split
    · rfl
    · exact id_rev _ _
  obtain ⟨dir,u,_⟩ := canonical_edge (oriented_ok ha) e
  exact ⟨dir,z.symm.trans u⟩

theorem id_legal (ha : T.ok a) (t : T.Best) : (T.identifier a).legal := by
  obtain ⟨dir,u⟩ := id_facing ha
  have hb := oriented_ok ha
  rw [Sight.Edge.legal,unblocked ha t,u]
  exact (Bool.and_eq_true _ _).mpr ⟨(Bool.and_eq_true _ _).mpr
    ⟨(Bool.and_eq_true _ _).mpr ⟨(Bool.and_eq_true _ _).mpr
      ⟨viewEnd_light hb _ _,viewEnd_light hb.rev _ _⟩,
      viewEnd_light (hb.sweep _).rev _ _⟩,viewEnd_light (hb.sweep _).rev _ _⟩,rfl⟩

theorem end_actual (ha : T.ok a) (dir : Bool) :
    (T.edgeView (T.base (oriented a)) dir (oriented a)).atEnd a.2 =
      T.edgeView (T.base a) dir a := by
  unfold oriented Sight.Edge.atEnd
  split
  · rfl
  next h =>
    rw [edge_reverse ha.rev,Ray.rev_rev,across,ite_eq_right h]
    exact edge_tint T a _ .z _

theorem front_actual (t : T.Ready C) (ha : T.ok a) (dir : Bool) :
    ∃ f, frontEdge C.D (T.number C.D a) a.2 f = T.edgeView (T.base a) dir a := by
  obtain ⟨d,u⟩ := id_facing ha
  unfold frontEdge
  rw [t.coded.decode ha,u]
  by_cases e : dir=d
  · subst dir;exact ⟨false,end_actual ha d⟩
  have f : (!d)=dir := by cases d <;> cases dir <;> simp_all
  refine ⟨true,?_⟩
  rw [Sight.Edge.flip,ite_eq_left rfl,edge_mirror (oriented_ok ha),end_actual ha,f]

end


end Net
end Crown.Frame
