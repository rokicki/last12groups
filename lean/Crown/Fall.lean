import Crown.Rise
/-! A triangle added along two rim edges. In the reverse direction
one new vertex reappears and the two new chords meet at it. -/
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

theorem pair {j : Ray} (ang : Angle h A B C) (i : C.power = -toll d h l C)
    (p : S.Rim (plus d h l A :: plus d h l B :: R) (a::b::L))
    (eb : e.2 = !h) (jb : j.2 = !h) (fresh : Fresh [e,j] ((a::b::L)::K)) :
    ∃ U : Site F, S.Keep U ((a::b::L)::K : Loops).flatten ∧
      U.Rim (A::C::B::R) (e::j::b::L) ∧ Good U (Tile.mk a j.rev e.rev l) ∧
      a.2=h ∧ [a,j.rev,e.rev].map U.tag = [A.tag,B.tag,C.tag] := by
  let x := F.go (S.mid a) A.col (-toll d h l A)
  let y := F.go (S.mid a) B.col (toll d h l B)
  let V := S.write e A.col A.tag C.tag x
  let U := V.write j C.col C.tag B.tag y
  have ev : V.col e = A.col ∧ V.tag e = A.tag ∧ V.tag e.rev = C.tag ∧ V.mid e = x :=
    S.write_spec e A.col A.tag C.tag x
  have eq : e.1 ≠ j.1 := by simpa using fresh.1
  have g : V.Same U e := V.write_off _ _ _ _ eq
  have jt : U.col j = C.col ∧ U.tag j = C.tag ∧ U.tag j.rev = B.tag ∧ U.mid j = y :=
    V.write_spec j C.col C.tag B.tag y
  have et : U.col e = A.col ∧ U.tag e = A.tag ∧ U.tag e.rev = C.tag ∧ U.mid e = x :=
    ⟨g.col.trans ev.1,g.tag.trans ev.2.1,g.far.trans ev.2.2.1,g.mid.trans ev.2.2.2⟩
  have k : S.Keep U ((a::b::L)::K : Loops).flatten := by
    apply Keep.trans (U:=V)
    · exact S.write_keeps _ _ _ _ ((apart _ _).mp (fresh.2 _ mem_cons_self))
    · exact V.write_keeps _ _ _ _ ((apart _ _).mp (fresh.2 _ (by simp)))
  have z := (keep_app.mp k).1.rim p
  simp only [rim_cons,span_cons] at z
  obtain ⟨f,v,r,tail⟩ := z
  change U.Fits A a at f
  change U.Fits B b at v
  have q : U.Fits A e := ⟨et.1,et.2.1⟩
  have u : U.Fits C e.rev := ⟨by rw [col_rev,et.1,eb,ang.ac],et.2.2.1⟩
  have w : U.Fits B j.rev := ⟨by rw [col_rev,jt.1,jb,<-ang.rot.rot.ac],jt.2.2.1⟩
  have n : U.Join e.rev a (toll d h l A) := by
    refine ⟨by rw [Ray.rev_rev,et.1,f.1],by rw [Ray.rev_rev,et.2.1,f.2],?_⟩
    rw [mid_rev,et.2.2.2,f.1,(k a (by simp)).mid]
    unfold x
    rw [F.add,Int.add_left_neg,F.zero]
  have o : U.Join a j.rev (toll d h l B) := by
    refine ⟨r.color.trans (v.1.trans w.1.symm),r.tag.trans (v.2.trans w.2.symm),?_⟩
    rw [w.1,(k a (by simp)).mid,mid_rev,jt.2.2.2]
  have m := U.edge3 ang f w u n o (by rw [Ray.rev_rev,jt.1]) (by rw [Ray.rev_rev,jt.2.1])
  obtain ⟨good,sign⟩ := triangle ang f w u n o m
  refine ⟨U,k,?_,good,sign,by simp [f.2,u.2,w.2]⟩
  refine ⟨q,⟨jt.1,jt.2.1⟩,?_,v,?_,?_⟩
  · have mr := U.join_rev m
    rw [Ray.rev_rev,Ray.rev_rev] at mr
    rw [i]
    exact mr
  · have nr := U.join_rev o
    rw [Ray.rev_rev] at nr
    have cmp := U.join_extend nr (c:=b) (n:=(plus d h l B).power) (by rw [Ray.rev_rev];exact r)
    change U.Join j b (-(toll d h l B) + (B.power + toll d h l B)) at cmp
    rwa [show -(toll d h l B) + (B.power + toll d h l B) = B.power by omega] at cmp
  · exact Span.less (n:=A.power) tail n

end Site
end Crown.Frame
