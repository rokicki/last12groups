import Crown.Uncover

/-! Attach a triangle to the hole, first across one rim edge and
then across two consecutive rim edges. -/
namespace Crown.Frame
open List Col
open Class12 (D Row Rows Paint par par_perm Integral Exact roll roll_perm
  Motion Rotates Rotations on_set injective_on map_extends nodup_cons_parts
  row_sub allperm par_point par_map par_xor par_agree)
variable {d : Job} {F : Frame d} {u : F.Names} {P Q : Rows} {r s : Row} {n : Int}

open Tile Loop
variable {S U : Site F} {a b c e : Ray} {L M N : Loop} {K : Loops}
variable {R W : List Port} {A B C : Port} {t : Tile} {J : List Tile} {m : Int}

namespace Site
variable {l : Ink}

theorem add_side (p : S.Rim (A::C::R) (e::c::L))
    (g : Good S (Tile.mk a b e.rev l)) (k : S.Fits B b)
    (w : B.power = load d b.2 B.col l) :
    S.Rim (plus d a.2 l A::B::plus d a.2 l C::R) (a::b::c::L) ∧
    [a,b,e.rev].map S.tag = [A.tag,B.tag,C.tag] := by
  obtain ⟨f,v,r,z⟩ := p
  have e1 := g.edge1
  have e2 := g.edge2
  have e3 := g.edge3
  change S.Join a b (load d b.2 (S.col b) l) at e1
  change S.Join b e.rev (load d e.rev.2 (S.col e.rev) l) at e2
  change S.Join e.rev a (load d a.2 (S.col a) l) at e3
  have u : S.Fits A a :=
    ⟨e3.color.symm.trans (by rw [Ray.rev_rev,f.1]),e3.tag.symm.trans (by rw [Ray.rev_rev,f.2])⟩
  have j : S.Fits C e.rev := ⟨r.color.trans v.1,r.tag.trans v.2⟩
  rw [k.1,<-w] at e1
  rw [j.1,<-show a.2 = e.rev.2 from g.ab.trans g.bc] at e2
  rw [u.1] at e3
  refine ⟨⟨u,k,e1,v,?_,z.more e3⟩,by simp [u.2,k.2,j.2]⟩
  have t := S.join_extend e2 (c:=c) (n:=C.power) (by rw [Ray.rev_rev];exact r)
  rw [Int.add_comm] at t
  exact t

theorem add_tip {j : Ray} (p : S.Rim (A::C::B::R) (e::j::b::L))
    (g : Good S (Tile.mk a j.rev e.rev l)) :
    S.Rim (plus d a.2 l A::plus d a.2 l B::R) (a::b::L) ∧
    [a,j.rev,e.rev].map S.tag = [A.tag,B.tag,C.tag] := by
  obtain ⟨f,w,k,v,r,z⟩ := p
  have e1 := g.edge1
  have e3 := g.edge3
  change S.Join a j.rev (load d j.rev.2 (S.col j.rev) l) at e1
  change S.Join e.rev a (load d a.2 (S.col a) l) at e3
  have u : S.Fits A a :=
    ⟨e3.color.symm.trans (by rw [Ray.rev_rev,f.1]),e3.tag.symm.trans (by rw [Ray.rev_rev,f.2])⟩
  have l0 : S.Fits B j.rev := ⟨r.color.trans v.1,r.tag.trans v.2⟩
  have l1 : S.Fits C e.rev := ⟨k.color.trans w.1,k.tag.trans w.2⟩
  rw [l0.1,<-show a.2=j.rev.2 from g.ab] at e1
  rw [u.1] at e3
  refine ⟨⟨u,v,?_,z.more e3⟩,by simp [u.2,l0.2,l1.2]⟩
  have t := S.join_extend e1 (c:=b) (n:=B.power) (by rw [Ray.rev_rev];exact r)
  rw [Int.add_comm] at t
  exact t

end Site
end Crown.Frame
