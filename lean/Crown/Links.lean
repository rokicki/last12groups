import Crown.Round
/-! At a boundary position the recorded number of triangles leads
from the outgoing edge to the incoming edge. -/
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

open Tile Loop
variable {L M : List Bay} {m n₀ k i₀ j₀ : Nat} {K : List Stamp}

def Linked (T : Net F) (x y : Bay) :=
  T.ok x.1 ∧ T.ray y.1 y.2 = x.1.rev

theorem strip_links {x : Bay} (ha : T.ok a) (g : T.Linked (T.tip a (i₀+m),2) x) :
    through T.Linked (T.tip a i₀,k) (T.strip a (i₀+1) m) x := by
  induction m generalizing i₀ k with
  | zero => exact g
  | succ m ih =>
    rw [strip_cons,through_cons]
    exact ⟨⟨ha.tip _,tip_two ha i₀⟩,ih (by rwa [Nat.add_right_comm])⟩

theorem Triple.linkC (g : T.Triple a b c) :
    T.Linked (T.cap b,2) (T.tip a 1,3) := by
  refine ⟨g.middle.rev.side,?_⟩
  have j : T.spin (T.tip a 1) = c := (tip_spin g.first 1).trans g.2.1
  change T.spin (T.spin (T.spin (T.tip a 1))) = (T.cap b).rev
  rw [j,g.rotate.spoke,cap,rev_side]

theorem half_links (ha : T.ok a) :
    through T.Linked (T.tip a 1,3) (T.strip a 2 (T.val a-3)) (T.tip a.rev 1,3) := by
  apply strip_links (i₀:=1) ha
  have g := triple ha.rev
  have h := g.linkC
  have v := ha.size
  have u := g.spoke
  rw [Ray.rev_rev] at u
  have j : T.val (T.side (T.side a.rev))=T.val a :=
    (spin_val g.middle).symm.trans (congrArg T.val u)
  have l : T.tip a (1+(T.val a-3))=T.cap (T.side (T.side a.rev)) := by
    let k := 1+(T.val a-3)
    have y : T.tip a k = T.tip (T.side (T.side a.rev)) (k+1) := by
      simp only [tip,ray,advance,<-advance_self,u]
    exact y.trans (tip_last g.middle (by unfold k;omega))
  rw [l];exact h

theorem pair_links (ha : T.ok a) : Round T.Linked (T.acrossRim a ++ T.acrossRim a.rev) := by
  have g := half_links ha.rev
  rw [Ray.rev_rev] at g
  exact round_split.mpr ⟨half_links ha,g⟩
end


end Net
end Crown.Frame
