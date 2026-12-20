import Crown.Star
/-! Inverting the drawing. A match gives actual flips, with the
prescribed clues on every spoke of the ring. -/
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

variable {f : Ray -> Clue} {p q : Clues}

structure Guides (T : Net F) (a : Ray) (f : Ray -> Clue) : Prop where
  here : T.ok a
  direct : Clues.direct (T.base a) a.2 ((T.ring a).map f)
  draw : Clues.draw (T.base a) ((T.ring a).map f) = T.star a

namespace Guides
variable (g : T.Guides a f)
include g

theorem eyes (m : b ∈ T.ring a) :
    (f b).pos=b.2 ∧ (f b).far=T.base b.rev ∧ (f (T.spin b)).prior=(f b).after := by
  obtain ⟨u,h⟩ := (direct_iff g.here).mp g.direct
  have t : (f b).pos=b.2 := by
    apply propagate (closes g.here) (p:=fun x => (f x).pos=x.2)
      _ (ring_here g.here) u _ m
    exact fun x l v => by rw [(h _ l).2.1,v,spin_snd]
  obtain ⟨hb,k⟩ := on_ring g.here m
  refine ⟨t,?_,(h _ m).2.2⟩
  rw [(h _ m).1,t,<-same_origin hb g.here k]
  exact (T.across _).symm

theorem right (m : b ∈ T.ring a) :
    Clue.dot (T.base b) (T.val b==4) (f b) (f (T.spin b)) = T.dot b := by
  have d := g.draw
  rw [draw_map (closes g.here),ring_len,star] at d
  obtain ⟨hb,k⟩ := on_ring g.here m
  rw [same_origin hb g.here k,show T.val b=T.val a from congrArg deg k]
  exact map_inj_left.mp d b m

theorem flags (m : b ∈ T.ring a) : (f b).mark = (T.val b.rev == 4) :=
  congrArg Dot.mark (g.right m)

theorem read : T.Read (T.home a) (fun x => (f x).after) := by
  intro b hb h
  have m := (member g.here hb).mpr h
  have l := g.right m
  have j := ring_next g.here m
  have y := g.right j
  have k := congrArg Dot.tone y
  change _=T.offer _ at k
  have p := (g.eyes j).2.1
  have t := (g.eyes m).2.2
  refine ⟨?_,?_,?_⟩
  · have e := Clue.shade (T.base b) (T.val b==4) (f b) (f (T.spin b))
    rw [l] at e
    exact e
  · intro v
    have w : T.val (T.spin b)=4 := (congrArg deg ((spin_home hb).trans h)).trans v
    rw [<-k]
    simp [Clue.dot,w,p,t]
  · intro v
    have w := no_two hb.spin.rev v
    rw [Ray.rev_rev] at w
    rw [<-k]
    simp [Clue.dot,w,g.flags j,v,t,spin_base hb]

theorem spell : ∃ S : Pick T, S.recolor.clues a=(T.ring a).map f := by
  have ha := g.here
  obtain ⟨S,j⟩ := g.read.realize
  refine ⟨S,?_⟩
  change (T.ring a).map S.recolor.clue = _
  apply map_congr_left
  intro b m
  obtain ⟨hb,y⟩ := on_ring ha m
  obtain ⟨c,hc,rfl⟩ := hb.before
  have l := (spin_home hc).symm.trans y
  obtain ⟨u,p,_⟩ := g.eyes m
  have t := (g.eyes ((member ha hc).mpr l)).2.2
  rw [clue,S.new_ink,S.new_ink]
  change Clue.mk _ (T.base _) (T.val _ == 4) _ _=_
  rw [show S.label (T.spin c).rev=S.label c from S.label_side hc,j _ hc l,j _ hb y,<-g.flags m,<-u,<-p,<-t]
end Guides

theorem ok.spell (ha : T.ok a) (d : Clues.direct (T.base a) a.2 p)
    (h : Clues.draw (T.base a) p=T.star a) : ∃ S : Pick T, S.recolor.clues a=p := by
  have u := congrArg List.length h
  rw [Clues.draw_length,star_len,<-ring_len] at u
  obtain ⟨f,rfl⟩ := indexed ha.nd u.symm
  exact Guides.spell ⟨ha,d,h⟩
end


end Net
end Crown.Frame
