import Five.Wings

/-! Reversing a spoke moves each flank anchor by one gap. Switching
sense exchanges the incident triangles and reflects every star. -/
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

open Sight
variable {i0 : Col}
variable {sense : Bool} {axis : Col}

theorem over_flank (ha : T.ok a) (dir : Bool) :
    T.sweep dir (T.sweep dir a).rev = (T.sweep (!dir) a.rev).rev := by
  cases dir
  · change T.prev (T.prev a).rev = (T.spin a.rev).rev
    rw [prev,Ray.rev_rev,prev]
    change T.side (T.side (T.side (T.side a.rev))) = T.side a.rev
    rw [third ha.rev]
  · change T.spin (T.side a) = (T.prev a.rev).rev
    rw [prev,Ray.rev_rev];exact (triple ha).toward

def edgeView (T : Net F) (axis : Col) (dir : Bool) (a : Ray) : Sight.Edge :=
  ⟨T.viewEnd axis dir a,T.viewEnd axis dir a.rev,T.viewEnd axis dir (T.sweep (!dir) a).rev,
    T.viewEnd axis dir (T.sweep dir a).rev,
    dye (inv axis) (T.viewTone dir a.rev),dye (inv axis) (T.viewTone dir a),
    T.shade axis (!dir) a,T.shade axis dir a⟩

theorem edge_reverse (ha : T.ok a) (axis : Col) (dir : Bool) :
    (T.edgeView axis dir a).reverse = T.edgeView axis dir a.rev := by
  simp only [edgeView,Sight.Edge.reverse,viewEnd_next (ha.sweep dir).rev,
    viewEnd_prev (ha.sweep (!dir)).rev,over_flank ha,shade_rev,Ray.rev_rev,Bool.not_not]

theorem edge_mirror (ha : T.ok a) (axis : Col) (dir : Bool) :
    (T.edgeView axis dir a).mirror = T.edgeView axis (!dir) a := by
  simp only [edgeView,Sight.Edge.mirror,viewEnd_mirror ha,viewEnd_mirror ha.rev,
    viewEnd_mirror (ha.sweep dir).rev,viewEnd_mirror (ha.sweep (!dir)).rev,
    viewTone_rev,Bool.not_not]

theorem edge_tint (T : Net F) (a : Ray) (axis i : Col) (dir : Bool) :
    (T.edgeView (Sight.rot axis i) dir a).tint i = T.edgeView axis dir a := by
  simp only [edgeView,Sight.Edge.tint,viewEnd_tint,shade_tint,dye_shift]

def oriented (a : Ray) := if a.2 then a else a.rev

theorem oriented_ok (ha : T.ok a) : T.ok (oriented a) := by unfold oriented;split;exact ha;exact ha.rev

theorem oriented_rev (a : Ray) : oriented a.rev = oriented a := by
  cases e : a.2 <;> simp [oriented,e]

theorem edge_direct (ha : T.ok a) (dir : Bool) :
    (T.edgeView (T.base a) dir a).direct a.2 =
      T.edgeView (T.base (oriented a)) dir (oriented a) := by
  unfold oriented Sight.Edge.direct
  split
  · rfl
  next h =>
    rw [edge_reverse ha]
    have k : T.base a = Sight.rot (T.base a.rev) Col.y := by
      rw [across,ite_eq_right h];exact (succ_pred _).symm
    rw [k,edge_tint]

theorem edge_canon (ha : T.ok a) (axis : Col) (dir : Bool) :
    (T.edgeView axis (!dir) a).canon = (T.edgeView axis dir a).canon := by
  have ne := mt order_inj (view_ne ha axis dir)
  rw [Sight.Edge.canon,Sight.Edge.canon,edge_mirror ha,edge_mirror ha,Bool.not_not]
  simp only [edgeView,viewTone_rev,Bool.not_not] at ne ⊢
  split <;> split <;> first | rfl | omega

def identifier (T : Net F) (a : Ray) :=
  (T.edgeView (T.base (oriented a)) true (oriented a)).canon

theorem id_rev (T : Net F) (a : Ray) : T.identifier a.rev = T.identifier a := by
  rw [identifier,oriented_rev,identifier]

theorem common (ha : T.ok a) (dir : Bool) :
    (T.edgeView (T.base a) dir a).normal a.2 = T.identifier a := by
  rw [Sight.Edge.normal,edge_direct ha,identifier]
  cases dir
  · exact edge_canon (oriented_ok ha) _ true
  · rfl

end


end Net
end Crown.Frame
