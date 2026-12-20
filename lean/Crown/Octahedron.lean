import Crown.OctRule

/-! Octahedral substitution at a plain triangle. -/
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
variable {I J : List Tile} {t : Tile}

variable {L M N : Loop} {f : Account} {R W : List Port} {A B C : Port} {e j₀ : Ray} {l : Ink} {h : Bool}

theorem sizes (ha : T.ok a) (p : T.val a ≠ 4) : 3 ≤ (T.home a).length := by
  have k := ha.size
  unfold val deg at k p
  omega

theorem at_least (ha : T.ok a) : 2 ≤ (T.home a).length := by
  have k := ha.size
  unfold val deg at k
  omega

theorem Triple.octahedron (g : T.Triple a b c) (t : T.Best) (p : T.plain a)
    (u : T.oct a) (v : T.oct b) (w : T.oct c) :
    Rule (T.val a) (T.val b) (T.val c)
         (T.val (T.cap b)) (T.val (T.cap c)) (T.val (T.cap a)) := by
  obtain ⟨D,y,z⟩ := g.apply_oct t p u v w
  have b0 := p.1.2
  have c0 := p.2
  unfold val at b0 c0
  rw [g.neighbor] at b0
  rw [g.2.1] at c0
  have hb : T.ok (T.cap b) := g.middle.rev.side
  have hc : T.ok (T.cap c) := g.last.rev.side
  have ha : T.ok (T.cap a) := g.first.rev.side
  have k (m : Nat) := increase y g.six m
  simp only [heap_count g.first.here.1,heap_count g.middle.here.1,heap_count g.last.here.1,
    heap_count hb.here.1,heap_count hc.here.1,heap_count ha.here.1,deg] at k
  refine arithmetic (sizes g.first p.1.1) (sizes g.middle b0) (sizes g.last c0)
    (at_least hb) (at_least hc) (at_least ha) ?_
  have d := k 4
  have e := k 6
  unfold Ahead at z
  omega

end Net
end Crown.Frame
