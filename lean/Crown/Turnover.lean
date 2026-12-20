import Crown.Petals
/-! Matching the boundary data of the two halves of the octahedron. -/
namespace Crown.Frame
open List Col
open Class12 (D Row Rows Paint par par_perm Integral Exact roll roll_perm
  Motion Rotates Rotations on_set injective_on map_extends nodup_cons_parts
  row_sub allperm par_point par_map par_xor par_agree)
variable {d : Job} {F : Frame d} {u : F.Names} {P Q : Rows} {r s : Row} {n : Int}

open Tile Loop
variable {S U : Site F} {a b c e : Ray} {L M N : Loop} {K : Loops}
variable {R W : List Port} {A B C : Port} {t : Tile} {J : List Tile} {m : Int}

variable {X Y Z : Port} {s₀ x₀ y₀ z₀ : Ink} {h : Bool}

def stamp (d : Job) (h : Bool) (l : Ink) (A : Port) : Port :=
  ⟨A.col,A.tag,toll d h l A⟩

def outside (d : Job) (h : Bool) (l : Ink) (A : Port) :=
  stamp d (!h) (mate A.col l) A

@[simp] theorem stamp_col (d : Job) (h : Bool) (l : Ink) (A : Port) :
    (stamp d h l A).col = A.col := rfl
@[simp] theorem stamp_tag (d : Job) (h : Bool) (l : Ink) (A : Port) :
    (stamp d h l A).tag = A.tag := rfl

theorem ports (d : Job) (h : Bool) (s : Ink) (i : Col) :
    load d h i s + load d (!h) i (mate (nextCol h i) s) +
        load d (!h) i (mate (nextCol (!h) i) s) = load d (!h) i (mate i s) := by
  cases d <;> cases h <;> cases s <;> cases i <;> decide

theorem single_port (g : Angle h A B C) (i : A.power = toll d h s₀ A) :
    doublePort d h (mate B.col s₀) (mate C.col s₀) A = outside d h s₀ A ∧
    doublePort d h (mate C.col s₀) (mate B.col s₀) A = outside d h s₀ A := by
  have q := ports d h s₀ A.col
  rw [<-g.ab,<-g.ac] at q
  unfold toll at i
  simp only [doublePort,plus,toll,Port.add,outside,stamp,i,Port.mk.injEq,true_and]
  exact ⟨q,by omega⟩

theorem trim_port (i : A.power = toll d h s₀ A) : stamp d h s₀ A = A :=
  by unfold stamp;rw [<-i]

theorem hex_reduce (g : Angle h A B C)
    (i : A.power = toll d h s₀ A) (j : B.power = toll d h s₀ B)
    (k : C.power = toll d h s₀ C) :
    hex d h (mate A.col s₀) (mate B.col s₀) (mate C.col s₀) A B C X Y Z =
      [outside d h s₀ C,Y,outside d h s₀ A,Z,outside d h s₀ B,X] := by
  rw [hex,(single_port g i).2,(single_port g.rot j).1,(single_port g.rot.rot k).1]

theorem flipped_hex (g : Angle h A B C)
    (u : X.col = A.col) (v : Y.col = B.col) (w : Z.col = C.col)
    (i : A.power = toll d h s₀ A) (j : B.power = toll d h s₀ B)
    (k : C.power = toll d h s₀ C)
    (p : X.power = toll d (!h) (mate A.col s₀) X)
    (q : Y.power = toll d (!h) (mate B.col s₀) Y)
    (r : Z.power = toll d (!h) (mate C.col s₀) Z) :
    Build d (hex d h (mate A.col s₀) (mate B.col s₀) (mate C.col s₀) A B C X Y Z)
      (petals h s₀ (mate A.col s₀) (mate B.col s₀) (mate C.col s₀))
      (twelveTags X Y Z A B C) := by
  let H := stamp d h s₀
  let O := outside d h s₀
  have x0 : (H X).col = A.col := u
  have y0 : (H Y).col = B.col := v
  have z0 : (H Z).col = C.col := w
  have x1 : (O C).col = C.col := rfl
  have y1 : (O A).col = A.col := rfl
  have z1 : (O B).col = B.col := rfl
  have g1 : Angle h (H X) (H Y) (H Z) :=
    ⟨by rw [x0,y0,g.ab],by rw [x0,z0,g.ac]⟩
  have u1 : Angle (!h) (H X) (O C) (H Y) :=
    ⟨by rw [x0,x1,g.ac],by rw [y0,x0,Bool.not_not,g.ab]⟩
  have v1 : Angle (!h) (H Y) (O A) (H Z) :=
    ⟨by rw [y0,y1,g.rot.ac],by rw [z0,y0,Bool.not_not,g.rot.ab]⟩
  have w1 : Angle (!h) (H Z) (O B) (H X) :=
    ⟨by rw [z0,z1,g.rot.rot.ac],by rw [x0,z0,Bool.not_not,g.rot.rot.ab]⟩
  have new := Build.hex (d:=d) (s₀:=s₀) (x₀:=mate (H X).col s₀)
    (y₀:=mate (H Y).col s₀) (z₀:=mate (H Z).col s₀)
    (Build.seed g1 rfl rfl rfl) u1 v1 w1 (by rw [x0];rfl) (by rw [y0];rfl) (by rw [z0];rfl)
  have xp : outside d h s₀ (H X) = X := by rw [outside,x0];exact trim_port p
  have yp : outside d h s₀ (H Y) = Y := by rw [outside,y0];exact trim_port q
  have zp : outside d h s₀ (H Z) = Z := by rw [outside,z0];exact trim_port r
  rw [hex_reduce g1 rfl rfl rfl,xp,yp,zp,x0,y0,z0] at new
  rw [hex_reduce g i j k]
  exact Build.turn (R:=[Z,O B,X]) (W:=[O C,Y,O A]) new
end Crown.Frame
