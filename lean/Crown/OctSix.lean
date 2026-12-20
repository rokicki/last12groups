import Crown.Oct
/-! The corner names of an octahedron and their multiplicities. -/
namespace Crown.Frame
open List Col
open Class12 (D Row Rows Paint par par_perm Integral Exact roll roll_perm
  Motion Rotates Rotations on_set injective_on map_extends nodup_cons_parts
  row_sub allperm par_point par_map par_xor par_agree)
variable {d : Job} {F : Frame d} {u : F.Names} {P Q : Rows} {r s : Row} {n : Int}

namespace Net
variable {T : Net F} {i j : D}
variable {a b c : Ray}

open Tile Loop
variable {I J : List Tile} {t : Tile}

variable {L M N : Loop} {f : Account} {R W : List Port} {A B C : Port} {e j₀ : Ray} {l : Ink} {h : Bool}

variable {U V X Y Z : Row} {D₀ : Rows}

theorem before_count (k : [r,s,U,X,Y,Z].Nodup) (p : D₀.Perm (Before r s U X Y Z ++ P)) :
    D₀.count r = P.count r + 3 ∧ D₀.count s = P.count s + 3 ∧ D₀.count U = P.count U + 3 ∧
    D₀.count X = P.count X + 1 ∧ D₀.count Y = P.count Y + 1 ∧ D₀.count Z = P.count Z + 1 := by
  simp only [nodup_cons,mem_cons,not_mem_nil,or_false,not_or,nodup_nil,not_false_eq_true,and_true] at k
  rcases k with ⟨⟨a,b,c,d,e⟩,⟨f,g,h,i⟩,⟨j,l,m⟩,⟨n,o⟩,t⟩
  simp [p.count_eq,Before,a,b,c,d,e,f,g,h,i,j,l,m,n,o,t,Ne.symm a,Ne.symm b,Ne.symm c,
    Ne.symm d,Ne.symm e,Ne.symm f,Ne.symm g,Ne.symm h,Ne.symm i,Ne.symm j,Ne.symm l,
    Ne.symm m,Ne.symm n,Ne.symm o,Ne.symm t] <;> omega

theorem before_skip (p : D₀.Perm (Before r s U X Y Z ++ P)) (a : Row)
    (b : a ∉ [r,s,U,X,Y,Z]) : D₀.count a = (Before X Y Z r s U ++ P).count a := by
  have l : a ∉ Before r s U X Y Z := by simp only [Before,mem_cons] at *;grind
  have m : a ∉ Before X Y Z r s U := by simp only [Before,mem_cons] at *;grind
  rw [p.count_eq,count_append,count_append,count_eq_zero.mpr l,count_eq_zero.mpr m]

theorem reverse_six (k : [r,s,U,X,Y,Z].Nodup) : [X,Y,Z,r,s,U].Nodup :=
  (perm_append_comm (l₁:=[r,s,U]) (l₂:=[X,Y,Z])).nodup_iff.mp k

namespace Triple
variable (g : T.Triple a b c)
include g

theorem new_color : T.base (T.cap b) = T.base a := g.rotate.other
theorem diff1 : T.home a ≠ T.home (T.cap c) ∧ T.home a ≠ T.home (T.cap a) := by
  have r : T.ok (T.cap c) := g.last.rev.side
  have p : T.ok (T.cap a) := g.first.rev.side
  constructor
  · intro w
    exact g.diff ((same_origin g.first r w).trans g.rotate.rotate.other)
  · intro w
    exact g.rotate.rotate.diff ((same_origin g.first p w).trans g.other).symm

theorem six : [T.home a,T.home b,T.home c,T.home (T.cap b),T.home (T.cap c),
    T.home (T.cap a)].Nodup := by
  simp only [nodup_cons,mem_cons,not_mem_nil,or_false,not_or,nodup_nil,not_false_eq_true,and_true]
  have j := g.rotate
  have k := j.rotate
  exact ⟨⟨g.separate,k.separate.symm,j.outside.symm,g.diff1.1,g.diff1.2⟩,
    ⟨j.separate,j.diff1.2,k.outside.symm,j.diff1.1⟩,
    ⟨k.diff1.1,k.diff1.2,g.outside.symm⟩,
    ⟨j.cap_diff,g.cap_diff.symm⟩,k.cap_diff⟩
end Triple

end Net
end Crown.Frame
