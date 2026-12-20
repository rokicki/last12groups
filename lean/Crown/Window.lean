import Crown.FourPass
/-! Views of a star from consecutive spokes. -/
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

open Crown.Frame.One


def place (T : Net F) (a : Ray) : Place := ⟨T.base a,a.2,T.star a⟩
def outer (T : Net F) (a : Ray) := T.offer (T.rimRay a).rev
def piece (T : Net F) (a : Ray) : Piece := ⟨T.guest a.rev,T.outer a⟩
def directData (T : Net F) (a : Ray) :=
  One.bill (T.place a) (T.piece (T.prev a)) (T.piece a) (T.piece (T.spin a))

theorem place_spin (ha : T.ok a) : T.place (T.spin a)=(T.place a).next := by
  simp only [place,spin_base ha,spin_snd,spin_star ha,Place.next]

theorem place_prev (ha : T.ok a) : T.place (T.prev a)=(T.place a).prev := by
  simp only [place,prev_base ha,prev_snd,prev_star ha,Place.prev]

theorem place_who (ha : T.ok a) : T.guest a.rev ∈ (T.place a).who (catalog d) :=
  guest_available ha

theorem place_pass (ha : T.ok a) (t : T.Best) :
    (T.place a).pass (T.guest a.rev) (T.guest (T.spin a).rev) := by
  simp only [place,Place.pass,star_len,star_was ha,star_now ha,<-spin_star ha,
    star_now ha.spin,guest_fan]
  exact local_step ha t

theorem four_outer (ha : T.ok a) (v : T.val a=4) :
    T.outer a ∈ (palette (T.base a)).filter (apart (T.offer a)) := by
  have g : T.Triple a (T.rimRay a) (T.side a) := triple ha
  have u := no_two ha v
  have w := no_two ha.spin ((spin_val ha).trans v)
  have m : T.free (T.rimRay a) := ⟨by rwa [<-g.edge_val],
    by rw [g.rotate.edge_val];exact w⟩
  refine mem_filter.mpr ⟨palette_far g.rotate m,?_⟩
  rw [<-g.offer]
  exact free_apart g.middle m

theorem window (ha : T.ok a) (v : T.val a=4) (t : T.Best) :
    SideOK (catalog d) (T.place a) (T.piece a) (T.piece (T.spin a)) := by
  refine ⟨place_who ha,by rw [<-place_spin ha];exact place_who ha.spin,?_⟩
  simp only [Place.rims,piece,place_pass ha t,↓reduceIte,Place.outs,guest_fan]
  split
  · rw [show (T.place a).w=T.star a from rfl,star_now ha]
    exact four_outer ha v
  next e => exact mem_singleton.mpr ((triple ha).known_outer e).symm

theorem around4 (ha : T.ok a) (v : T.val a=4) :
    T.spin (T.spin (T.spin (T.spin a)))=a := by
  have w := ha.read.2
  rw [v] at w
  exact w

theorem prev4 (ha : T.ok a) (v : T.val a=4) :
    T.prev a = T.spin (T.spin (T.spin a)) :=
  spin_inj ha.prev ha.spin.spin.spin ((spin_prev ha).trans (around4 ha v).symm)
end


end Net
end Crown.Frame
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

open Crown.Frame.One


def dFee (T : Net F) (B : Book) (f : Ray) := B.direct (T.directData f)

theorem pair_view (ha : T.ok a) (v₄ : T.val (T.spin a).rev=4) :
    T.directData (T.spin a).rev =
      doubleKey (T.base a) a.2 (T.offer a.rev) (T.offer (T.spin (T.spin a)))
      (T.guest (T.spin a)) (T.guest a.rev) (T.guest (T.spin a).rev)
      (T.guest (T.spin (T.spin a)).rev) := by
  have g : T.Triple a (T.rimRay a) (T.spin a).rev := triple ha
  have j : T.Triple (T.spin a) (T.prev (T.spin a).rev) (T.spin (T.spin a)).rev :=
    by rw [prev,Ray.rev_rev];exact triple ha.spin
  have x : T.base (T.spin a).rev=nextCol (!a.2) (T.base a) := g.shade
  have y : (T.spin a).rev.2=a.2 := g.rotate.rotate.same
  have u : T.outer (T.prev (T.spin a).rev)=T.offer (T.spin (T.spin a)) := by
    rw [outer,j.rotate.rim,Ray.rev_rev]
  have v : T.outer (T.spin a).rev=T.offer a.rev := by rw [outer,g.rotate.rotate.rim]
  simp only [directData,One.bill,place,piece,x,y,u,v,g.toward,Ray.rev_rev,
    <-j.toward,guest_turn ha.spin.spin.rev]
  rw [<-g.before,guest_prev ha.rev,doubleKey,guest_fan,thin_full (show T.val (T.spin a).rev ≤ 6 by omega)]
end


end Net
end Crown.Frame
