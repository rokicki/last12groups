import Crown.Angle
/-! A triangle added on a single rim edge. Read backwards it is an
ear. The new chord is determined by the two exposed sides. -/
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
variable {h : Bool} {l : Ink}

theorem ear (ang : Angle h A B C) (i : B.power = toll d h l B)
    (p : S.Rim (plus d h l A :: B :: plus d h l C :: R) (a::b::c::L))
    (eb : e.2 = !h) (fresh : Fresh [e] ((a::b::c::L)::K)) :
    ∃ U : Site F, S.Keep U ((a::b::c::L)::K : Loops).flatten ∧
      U.Rim (A::C::R) (e::c::L) ∧ Good U (Tile.mk a b e.rev l) ∧
      a.2=h ∧ [a,b,e.rev].map U.tag = [A.tag,B.tag,C.tag] := by
  let g := F.go (S.mid a) A.col (-toll d h l A)
  let U := S.write e A.col A.tag C.tag g
  have wt : U.col e = A.col ∧ U.tag e = A.tag ∧ U.tag e.rev = C.tag ∧ U.mid e = g :=
    S.write_spec e A.col A.tag C.tag g
  have k : S.Keep U ((a::b::c::L)::K : Loops).flatten :=
    S.write_keeps _ _ _ _ ((apart _ _).mp (fresh.2 _ mem_cons_self))
  have z := (keep_app.mp k).1.rim p
  simp only [rim_cons,span_cons] at z
  obtain ⟨f,y,m,v,r,rw0⟩ := z
  change U.Fits A a at f
  change U.Fits C c at v
  rw [i] at m
  have u : U.Fits A e := ⟨wt.1,wt.2.1⟩
  have x : U.Fits C e.rev := ⟨by rw [col_rev,wt.1,eb,ang.ac],wt.2.2.1⟩
  have j : U.Join e.rev a (toll d h l A) := by
    refine ⟨by rw [Ray.rev_rev,wt.1,f.1],by rw [Ray.rev_rev,wt.2.1,f.2],?_⟩
    rw [mid_rev,wt.2.2.2,f.1,(k a (by simp)).mid]
    unfold g
    rw [F.add,Int.add_left_neg,F.zero]
  have n := U.edge3 ang f y x j m (r.color.trans v.1) (r.tag.trans v.2)
  obtain ⟨good,sign⟩ := triangle ang f y x j m n
  refine ⟨U,k,?_,good,sign,by simp [f.2,y.2,x.2]⟩
  refine ⟨u,v,?_,?_⟩
  · have nr := U.join_rev n
    rw [Ray.rev_rev] at nr
    have cmp := U.join_extend nr (c:=c) (n:=(plus d h l C).power) (by rw [Ray.rev_rev]; exact r)
    change U.Join e c (-(toll d h l C) + (C.power + toll d h l C)) at cmp
    rwa [show -(toll d h l C) + (C.power + toll d h l C) = C.power by omega] at cmp
  · exact Span.less (n:=A.power) rw0 j

end Site
end Crown.Frame
