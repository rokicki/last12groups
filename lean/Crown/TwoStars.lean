import Crown.Strip
/-! Open the full stars at both ends of an edge. -/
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

def acrossRim (T : Net F) (a : Ray) :=
  (T.tip a 1,3) :: T.strip a 2 (T.val a-3)
def firstStamps (T : Net F) (a : Ray) :=
  T.takeStamps (T.spin a) (T.val a-1) ++ [T.stamp a]
def pairStamps (T : Net F) (a : Ray) :=
  T.takeStamps (T.spin a.rev) (T.val a.rev-2) ++ T.firstStamps a
def filled (T : Net F) (a : Ray) := replicate (T.val a) (T.home a)

theorem Triple.spoke (g : T.Triple a b c) : T.spin b = a.rev := by
  rw [<-rev_side,g.2.2.2]

theorem Triple.one (g : T.Triple a b c) :
    T.Opened ((T.cap a,2)::(b,2)::(T.tip a 1,2)::T.strip a 2 (T.val a-3))
      (T.firstStamps a) (T.filled a) := by
  have ha := g.first
  have v := ha.size
  have p : T.off a [(b,1)] := by
    rw [off_cons]; exact ⟨g.separate.symm,by simp [off]⟩
  have w := g.begin.turn (L:=[(a,1),(b,1)]) (M:=[(c,1)])
  have z : (T.spin a).rev=c := g.2.1
  have h := Opened.close (L:=[]) (m:=1) (k:=1) (n₀:=1) (j₀:=T.val a-3+1)
    ha g.middle (c:=T.spin a) rfl (by decide) (by omega) g.spoke
    (by rw [z];exact w) p
  rw [show T.val a-3+1+1=T.val a-1 by omega,append_nil] at h
  change T.Opened ((T.tip a 1,2)::(T.strip a 2 (T.val a-3+1) ++ [(b,2)]))
    (T.firstStamps a) (T.filled a) at h
  rw [strip_last,tip_last ha (by omega : 2+(T.val a-3)+1=T.val a),append_assoc] at h
  exact Opened.turn (L:=(T.tip a 1,2)::T.strip a 2 (T.val a-3))
    (M:=[(T.cap a,2),(b,2)]) h

theorem Triple.both (g : T.Triple a b c) :
    T.Opened (T.acrossRim a ++ T.acrossRim a.rev)
      (T.pairStamps a) (T.filled a.rev ++ T.filled a) := by
  have ha := g.first
  have v := ha.size
  have hb := g.middle
  have m : T.val b = T.val a.rev := congrArg deg g.neighbor.symm
  have l := hb.size
  have p : T.off b ((T.tip a 1,2)::T.strip a 2 (T.val a-3)) := by
    rw [<-tip_zero g]
    rw [off_cons]
    exact ⟨fun h => absurd (tip_inj ha (by omega : 1<T.val a) (by omega : 0<T.val a) h)
      (by decide),strip_off ha 0 (by omega) (by omega) (by omega)⟩
  have j : T.ray b 2 = T.spin a.rev := congrArg T.spin g.spoke
  have t : T.ray (T.tip a 1) 2 = b.rev := (tip_two ha 0).trans (congrArg Ray.rev (tip_zero g))
  have h := g.one.close (j₀:=T.val a.rev-3) hb (ha.tip 1) j (by decide) (by omega) t p
  rw [m,<-g.neighbor,show T.val a.rev-3+1=T.val a.rev-2 by omega] at h
  exact Opened.turn (L:=T.acrossRim a.rev) (M:=T.acrossRim a) (by
    simp only [acrossRim,cons_append]
    exact h)

theorem ok.both (ha : T.ok a) :
    T.Opened (T.acrossRim a ++ T.acrossRim a.rev)
      (T.pairStamps a) (T.filled a.rev ++ T.filled a) := (triple ha).both
end


end Net
end Crown.Frame
