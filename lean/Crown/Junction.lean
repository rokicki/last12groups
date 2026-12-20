import Crown.Rim
/-! Identification of the edge codes and end conditions on a patch. -/
namespace Crown.Frame
open List Col
open Class12 (D Row Rows Paint par par_perm Integral Exact roll roll_perm
  Motion Rotates Rotations on_set injective_on map_extends nodup_cons_parts
  row_sub allperm par_point par_map par_xor par_agree)
variable {F : Frame .C1} {u : F.Names} {P Q : Rows} {r s : Row} {n : Int}

namespace Net
variable {T : Net F} {i j : D}
variable {a b c : Ray}

noncomputable section
open Classical

open Crown.Frame.One


theorem central.key (k : T.central a) (ha : T.ok a) :
    T.patchKey a=T.link (T.entryRay a) := by
  have g := e2_triple ha
  have l : T.guest (T.entryRay a)=(T.guest (T.e2 a).rev).prev := by
    rw [<-guest_prev ha.e2.rev,g.before]
  have r : T.guest (T.entryRay a).rev=(T.guest (T.e3 a).rev).next := by
    rw [<-guest_turn ha.e3.rev,g.toward]
  rw [patchKey,rimEdge,Place.rimKey,link,r,l]
  simp only [piece,place,Place.j,g.color,g.spoke,Ray.rev_rev,k.e2_val ha,beq_self_eq_true,
    <-g.same]
  rfl

theorem inner.enter (k : T.inner a) (ha : T.ok a) :
    T.reach (T.entryRay a)=(T.patchKey a,T.link (T.rightRay a)) := by
  rw [reach,k.1.key ha,(e2_triple ha).spoke,rect_left ha k.2,
    (outer_triple ha).toward,Ray.rev_rev]

theorem Triple.leave (g : T.Triple a b c) (k : T.inner a) :
    T.reach (T.rightRay a)=(T.link (T.rightRay a),T.patchKey c) := by
  rw [reach,(g.rotate.rotate.center_turn.mp k.1).key g.last,(outer_triple g.first).spoke,
    g.rect_right k.1,g.rect_exit,Ray.rev_rev]

theorem central.end_view (k : T.central a) (ha : T.ok a) :
    (T.place (T.e2 a)).endsAt (T.piece (T.cap a)) := by
  have t : T.outer (T.cap a)=.one .o := by
    rw [outer,(cap_triple ha).rim,Ray.rev_rev,k.zero]
  have z : T.base (T.e2 a)=T.base (T.cap a) := (spin_base ha.e1).trans (spin_base ha.cap)
  simp only [Place.endsAt,piece,t,place,star_now ha.e2,k.e2_zero ha,<-spin_star ha.e2,
    <-spin_star ha.e2.spin,show T.spin (T.spin (T.e2 a))=T.cap a from k.e3_back ha,star_now ha.cap,k.own ha,z,zeroPair,beq_self_eq_true,
    Bool.and_self]

theorem front_color (ha : T.ok a) : (T.place (T.e2 a)).j=T.base a.rev := by
  rw [Place.j,place,(cap_triple ha).color]
  simp only [e2,e1,spin_snd,spin_base ha.cap,spin_base ha.cap.spin,Bool.not_not]

theorem rear_color (ha : T.ok a) : (T.place (T.e2 a)).k=T.base a := by
  rw [Place.k,place,<-prev_base ha]
  have z := (cap_triple ha).shade
  simp only [e2,e1,spin_snd,spin_base ha.cap,spin_base ha.cap.spin,Bool.not_not,z]

theorem Triple.start_end (g : T.Triple a b c) (p : T.central a)
    (q : T.Rect a) (h : T.qID b= -1) : T.beginAt (T.e2 a) := by
  have ha := g.first
  have u : T.home (T.cap a).rev=T.home b :=
    (cap_triple ha).neighbor.trans g.neighbor
  have v : (T.guest (T.cap a).rev).tag= -1 :=
    (tag_origin g.middle ha.cap.rev u).trans (high_tag g.middle h)
  have w := (q.shift ha ha.prev (prev_home ha)).1
  rw [beginAt,<-e3,p.e3_back ha,show T.prev (T.e2 a)=T.e1 a from prev_spin ha.e1,
    Place.beginAt,p.end_view ha,rear_color ha]
  rw [prev_base ha] at w
  simp only [piece,v,e1_eq ha,Ray.rev_rev,w,beq_self_eq_true,Bool.and_self]

theorem Triple.finish_end (g : T.Triple a b c) (p : T.central a)
    (h : T.qID a= -1) (q : T.Rect b) : T.finishAt (T.e2 a) := by
  have ha := g.first
  have u : T.home (T.cap a).rev=T.home b :=
    (cap_triple ha).neighbor.trans g.neighbor
  have w := (q.shift g.middle ha.cap.rev u).1
  rw [same_origin ha.cap.rev ha.rev (cap_triple ha).neighbor] at w
  have v : (T.guest (T.prev a)).tag= -1 :=
    (tag_origin ha ha.prev (prev_home ha)).trans (high_tag ha h)
  rw [finishAt,<-e3,p.e3_back ha,show T.prev (T.e2 a)=T.e1 a from prev_spin ha.e1,
    Place.finishAt,p.end_view ha,front_color ha]
  simp only [piece,e1_eq ha,Ray.rev_rev,v,w,beq_self_eq_true,Bool.and_self]
end


end Net
end Crown.Frame
