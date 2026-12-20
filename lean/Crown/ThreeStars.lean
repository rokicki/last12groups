import Crown.TwoStars
/-! Opening the third corner leaves three similar rim segments. -/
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

def sectionRim (T : Net F) (a : Ray) :=
  (T.tip a 2,3) :: T.strip a 3 (T.val a-4)

theorem Triple.acrossB (g : T.Triple a b c) :
    T.acrossRim a.rev = T.sectionRim b ++ [(T.cap b,2)] := by
  have m : T.val a.rev = T.val b := congrArg deg g.neighbor
  have h := g.middle.size
  rw [acrossRim,sectionRim,m,<-g.spoke,
    show T.val b-3=T.val b-4+1 by omega,cons_append]
  change (T.tip b 2,3)::T.strip b 3 (T.val b-4+1) = _
  rw [strip_last,tip_last g.middle (by omega : 3+(T.val b-4)+1=T.val b)]

theorem Triple.pairForThree (g : T.Triple a b c) :
    T.Opened ((T.cap b,2)::(T.tip a 1,3)::(T.tip a 2,2)::
      (T.strip a 3 (T.val a-4) ++ T.sectionRim b))
      (T.pairStamps a) (T.filled b ++ T.filled a) := by
  have z : T.filled a.rev = T.filled b := by simp only [filled,val,g.neighbor]
  have w := g.both
  rw [z,g.acrossB,<-append_assoc] at w
  have v := g.first.size
  apply Opened.turn (M:=[(T.cap b,2)]) (L:=(T.tip a 1,3)::(T.tip a 2,2)::
    (T.strip a 3 (T.val a-4) ++ T.sectionRim b))
  rw [acrossRim,show T.val a-3=T.val a-4+1 by omega,strip_cons] at w
  exact w

theorem Triple.offC (g : T.Triple a b c) :
    T.off (T.tip a 1) ((T.tip a 2,2)::(T.strip a 3 (T.val a-4) ++ T.sectionRim b)) := by
  have u := g.first.size
  have v := g.middle.size
  have y : T.home (T.tip a 1) = T.home (T.tip b 0) := by
    rw [tip_head g.first,g.2.1,tip_zero g.rotate]
  rw [off_cons,off_app]
  refine ⟨fun e => absurd (tip_inj g.first (by omega : 2<T.val a)
    (by omega : 1<T.val a) e) (by decide),strip_off g.first 1 (by omega) (by omega)
    (by omega),?_⟩
  rw [sectionRim,off_cons]
  unfold off
  rw [y]
  exact ⟨fun e => absurd (tip_inj g.middle (by omega : 2<T.val b) (by omega : 0<T.val b) e)
    (by decide),strip_off g.middle 0 (by omega) (by omega) (by omega)⟩

def triStamps (T : Net F) (a c : Ray) :=
  T.takeStamps (T.ray c 2) (T.val c-3) ++ T.pairStamps a

theorem Triple.three (g : T.Triple a b c) :
    T.Opened (T.sectionRim a ++ (T.sectionRim b ++ T.sectionRim c))
      (T.triStamps a c) (T.filled c ++ (T.filled b ++ T.filled a)) := by
  have u := g.first
  have v := g.last.size
  have h : T.spin (T.tip a 1) = c := (tip_spin u 1).trans g.2.1
  have m := spin_home (u.tip 1)
  rw [h] at m
  have y : T.val (T.tip a 1) = T.val c := congrArg deg m.symm
  have j : T.ray (T.tip a 1) 3 = T.ray c 2 := by
    change T.spin (T.spin (T.spin (T.tip a 1))) = _
    rw [h];rfl
  have x : (T.ray c 2).rev=T.cap b := by
    change (T.spin (T.spin c)).rev=_
    rw [g.rotate.spoke];rfl
  have z := g.pairForThree
  rw [<-x] at z
  have q := z.close (j₀:=T.val c-4) (u.tip 1) (u.tip 2) j (by decide)
    (by omega) (tip_two u 1) g.offC
  rw [y,<-m,show T.val c-4+1=T.val c-3 by omega] at q
  rw [<-append_assoc]
  apply Opened.turn (L:=T.sectionRim c)
  simp only [sectionRim,cons_append]
  exact q
end


end Net
end Crown.Frame
