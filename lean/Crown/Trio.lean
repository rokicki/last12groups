import Crown.Dig

/-! The three outside triangles of a given face are distinct.
The opposite vertices have the colors of the three old corners. -/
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

def cap (T : Net F) (a : Ray) := T.side a.rev
def wing (T : Net F) (a : Ray) := T.side (T.cap a)
def Triple (T : Net F) (a b c : Ray) :=
  T.ok a ∧ T.side a=c ∧ T.side c=b ∧ T.side b=a

theorem triple (ha : T.ok a) : T.Triple a (T.side (T.side a)) (T.side a) :=
  ⟨ha,rfl,rfl,third ha⟩

namespace Triple
variable (g : T.Triple a b c)
include g
theorem first : T.ok a := g.1
theorem last : T.ok c := g.2.1 ▸ g.1.side
theorem middle : T.ok b := g.2.2.1 ▸ g.last.side
theorem rotate : T.Triple b c a := ⟨g.middle,g.2.2.2,g.2.1,g.2.2.1⟩

theorem same : a.2 = b.2 := by rw [<-g.2.2.2,side_snd]
theorem label : T.ink b = T.ink a := by rw [<-side_ink g.middle,g.2.2.2]
theorem neighbor : T.home a.rev = T.home b := by
  rw [<-next_vertex g.first,g.2.1,g.2.2.1]

theorem color : T.base b = nextCol a.2 (T.base a) := by
  rw [<-same_origin g.first.rev g.middle g.neighbor,across]; rfl

theorem angle (e : a.2=h) : Angle h (T.port a) (T.port b) (T.port c) := by
  subst h
  refine ⟨g.color,?_⟩
  change T.base c = nextCol (!a.2) (T.base a)
  rw [g.rotate.color,<-g.same,g.color,next_next]

theorem other : T.base (T.cap a) = T.base c := by
  rw [cap,<-g.2.1,side_base g.first.rev,side_base g.first,Ray.rev_snd,across]
  cases a.2 <;> simp

theorem outside : T.home (T.cap a) ≠ T.home c := by
  rw [cap,<-g.2.1]
  exact (distinct_corner g.first).symm

theorem separate : T.home a ≠ T.home b := by
  rw [<-g.neighbor];exact distinct_base g.first

theorem diff : T.base a ≠ T.base b := by
  rw [<-same_origin g.first.rev g.middle g.neighbor]
  exact T.base_ne a

theorem cap_diff : T.home (T.cap a) ≠ T.home (T.cap b) := by
  intro q
  have k := same_origin g.first.rev.side g.middle.rev.side q
  change T.base (T.cap a) = T.base (T.cap b) at k
  rw [g.other,g.rotate.other] at k
  exact g.rotate.rotate.diff k

theorem away : b.rev ≠ T.cap a ∧ b.rev ≠ T.wing a := by
  constructor
  · exact fun e => g.outside ((congrArg T.home e.symm).trans g.rotate.neighbor)
  · intro e
    have w := next_vertex g.first.rev
    rw [Ray.rev_rev] at w
    exact g.rotate.rotate.separate (g.rotate.neighbor.symm.trans
      ((congrArg T.home e).trans w))

theorem apart : a.rev ≠ T.cap b ∧ a.rev ≠ T.wing b := by
  have z : T.side (T.wing b) = b.rev := third g.middle.rev
  constructor
  · intro e
    exact g.away.2 ((congrArg T.side (congrArg T.side e)).trans z).symm
  · intro e
    exact g.away.1 ((congrArg T.side e).trans z).symm

theorem other_sign : a.rev ≠ b := by
  intro e
  have w := congrArg Prod.snd e
  rw [Ray.rev_snd,g.same] at w
  simp at w
end Triple

end Net
end Crown.Frame
