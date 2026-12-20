import Crown.Keep
/-! The three visits contributed by one triangle. -/
namespace Crown.Frame
open List Col
open Class12 (D Row Rows Paint par par_perm Integral Exact roll roll_perm
  Motion Rotates Rotations on_set injective_on map_extends nodup_cons_parts
  row_sub allperm par_point par_map par_xor par_agree)
variable {d : Job} {F : Frame d} {u : F.Names} {P Q : Rows} {r s : Row} {n : Int}

open Tile Loop
variable {S U : Site F} {a b c e : Ray} {L M N : Loop} {K : Loops}
variable {R W : List Port} {A B C : Port} {t : Tile} {J : List Tile} {m : Int}

def toll (d : Job) (h : Bool) (l : Ink) (A : Port) := load d h A.col l
def plus (d : Job) (h : Bool) (l : Ink) (A : Port) := A.add (toll d h l A)

structure Angle (h : Bool) (A B C : Port) : Prop where
  ab : B.col = nextCol h A.col
  ac : C.col = nextCol (!h) A.col

variable {h : Bool} {l : Ink}

theorem Angle.rot (k : Angle h A B C) : Angle h B C A := by
  constructor
  · rw [k.ab,k.ac,next_next]
  · rw [k.ab,next_back]

theorem next_unique (i : Col) (u v : Bool) (e : nextCol u i = nextCol v i) : u=v := by
  revert e
  cases i <;> cases u <;> cases v <;> decide

namespace Site

theorem Fits.add (p : S.Fits A a) (n : Int) : S.Fits (A.add n) a := p

theorem polarity (f : S.Fits A a) (g : S.Fits B b) (j : S.Join a b n)
    (e : B.col = nextCol h A.col) : a.2 = h := by
  apply next_unique A.col
  rw [<-e,<-f.1,<-g.1,<-j.color,col_rev]

theorem arise (p : S.Fits A a) (q : S.Fits B b) (j : S.Join a b n) :
    B.col = nextCol a.2 A.col := by
  rw [<-q.1,<-p.1,<-j.color,col_rev]

theorem edge3 (S : Site F) (g : Angle h A B C) (f : S.Fits A a) (k : S.Fits B b)
    (v : S.Fits C c) (m : S.Join c a (toll d h l A)) (p : S.Join a b (toll d h l B))
    (q : S.col b.rev = C.col) (z : S.tag b.rev = C.tag) :
    S.Join b c (toll d h l C) := by
  refine ⟨q.trans v.1.symm,z.trans v.2.symm,?_⟩
  have e := load_three F h A.col l (S.mid c)
  rw [<-g.ab,<-g.ac,<-f.1,<-k.1,<-v.1] at e
  have t := m.frame
  have u := p.frame
  unfold toll at *
  rw [<-f.1] at t
  rw [<-k.1] at u
  rw [<-v.1]
  rwa [t,u] at e

theorem triangle (g : Angle h A B C) (f : S.Fits A a) (k : S.Fits B b)
    (v : S.Fits C c) (m : S.Join c a (toll d h l A)) (p : S.Join a b (toll d h l B))
    (q : S.Join b c (toll d h l C)) :
    Good S (Tile.mk a b c l) ∧ a.2 = h := by
  have x := polarity f k p g.ab
  have y := polarity k v q g.rot.ab
  have z := polarity v f m g.rot.rot.ab
  refine ⟨⟨x.trans y.symm,y.trans z.symm,?_,?_,?_⟩,x⟩
  · simp only [y,k.1];exact p
  · simp only [z,v.1];exact q
  · simp only [x,f.1];exact m

end Site
end Crown.Frame
