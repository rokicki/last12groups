import Crown.AddFour
/-! Verification of the two numerical updates. -/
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

variable {U V : Sketch} {I : List Ray}

theorem four_eqs (ha : T.ok a) (v : T.val a=4) :
    T.ink (T.ray a 2) = mate (T.base a) (T.ink a) ∧
    T.ink (T.ray a 3) = mate (T.base a) (T.ink (T.spin a)) ∧
    T.ink a.rev = mate (T.base a) (T.ink (T.spin a)) := by
  have k := opposite ha.spin ((spin_val ha).trans v)
  rw [spin_base ha] at k
  have j : T.spin (T.ray a 3) = a := by
    change T.ray a 4=a;rw [<-v,ha.read.2]
  refine ⟨opposite ha v,k,?_⟩
  exact ((congrArg (fun x : Ray => T.ink x.rev) j).symm.trans (across_ink (ha.adv 3))).trans k

theorem expand_two (s : T.Shows U ((c,m)::(a,2)::(b,n₀)::L) I)
    (w : Round T.Linked ((c,m)::(a,2)::(b,n₀)::L))
    (q : T.Solo ((c,m)::(a,2)::(b,n₀)::L)) (v : T.val a=4) :
    T.Has (U.two (T.look (c,m)) (T.look (a,2)) (T.look (b,n₀)) (L.map T.look)
      (T.ink a) (T.ink (T.spin a))) := by
  have h := s.cut.extend w q v (by decide) (by decide : 2+(1+1)=4)
  rw [round_cons,through_cons,through_cons] at w
  have ha : T.ok a := w.2.1.1
  have hc : T.ok c := w.1.1
  have g : T.ray a 2=c.rev := w.1.2
  have j : T.ray b n₀=a.rev := w.2.1.2
  obtain ⟨x,y,z⟩ := four_eqs ha v
  refine ⟨(T.rimRay c.rev,m+1)::(T.rimRay (T.spin c.rev),2)::(b,n₀+1)::L,
    a::I,?_,forall_mem_cons.mpr ⟨ha,s.inside⟩,?_,?_,?_⟩
  · have t : T.takeStamps c.rev 2 = [(!a.2,mate (T.base a) (T.ink (T.spin a))),
        (a.2,mate (T.base a) (T.ink a))] := by
      change [( (T.spin c.rev).2,T.ink (T.spin c.rev)),(c.rev.2,T.ink c.rev)]=_
      rw [<-g,x,show T.spin (T.ray a 2)=T.ray a 3 from rfl,y]
      simp only [ray,advance,spin_snd,Bool.not_not]
    rw [t] at h
    exact h
  · refine sound_cons.mpr ⟨⟨hc.rev.rim,Nat.zero_lt_succ _⟩,sound_cons.mpr
      ⟨⟨hc.rev.spin.rim,Nat.zero_lt_succ _⟩,sound_cons.mpr
        ⟨⟨(show T.ok b from through_ok w.2.2),Nat.zero_lt_succ _⟩,?_⟩⟩⟩
    have r := s.sound
    simp only [sound_cons] at r
    exact r.2.2.2
  · simp only [map_cons,look_front hc,look_back T b n₀,j,z]
    have k : T.spin c.rev = T.ray a 3 := congrArg T.spin g.symm
    rw [k,look_extra ha v,<-g,x];rfl
  · rw [map_cons,s.core,v];rfl

theorem expand_three (s : T.Shows U ((c,m)::(a,3)::(b,n₀)::L) I)
    (w : Round T.Linked ((c,m)::(a,3)::(b,n₀)::L))
    (q : T.Solo ((c,m)::(a,3)::(b,n₀)::L)) (v : T.val a=4) :
    T.Has (U.three (T.look (c,m)) (T.look (a,3)) (T.look (b,n₀)) (L.map T.look)
      (T.ink (T.spin a))) := by
  have h := s.cut.extend w q v (by decide) (by decide : 3+(0+1)=4)
  rw [round_cons,through_cons,through_cons] at w
  have ha : T.ok a := w.2.1.1
  have hc : T.ok c := w.1.1
  have g : T.ray a 3=c.rev := w.1.2
  have j : T.ray b n₀=a.rev := w.2.1.2
  obtain ⟨_,y,z⟩ := four_eqs ha v
  refine ⟨(T.rimRay c.rev,m+1)::(b,n₀+1)::L,a::I,?_,forall_mem_cons.mpr ⟨ha,s.inside⟩,?_,?_,?_⟩
  · have t : T.takeStamps c.rev 1 = [(!a.2,mate (T.base a) (T.ink (T.spin a)))] := by
      change [(c.rev.2,T.ink c.rev)]=_
      rw [<-g,y]
      simp only [ray,advance,spin_snd,Bool.not_not]
    rw [t] at h
    exact h
  · have r := s.sound
    simp only [sound_cons] at r
    exact sound_cons.mpr ⟨⟨hc.rev.rim,Nat.zero_lt_succ _⟩,sound_cons.mpr
      ⟨⟨(show T.ok b from through_ok w.2.2),Nat.zero_lt_succ _⟩,r.2.2.2⟩⟩
  · simp only [map_cons,look_front hc,look_back T b n₀,j,z]
    rw [<-g,y];rfl
  · rw [map_cons,s.core,v];rfl
end


end Net
end Crown.Frame
