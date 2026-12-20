import Crown.Trio
/-! A central triangle and its three neighbors give a hexagonal rim.
The initial vertex here is the third corner of the center. -/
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

def doublePort (d : Job) (h : Bool) (t u : Ink) (A : Port) :=
  plus d (!h) u (plus d (!h) t A)

def hex (d : Job) (h : Bool) (x y z : Ink) (A B C X Y Z : Port) :=
  [doublePort d h x y C,Y,doublePort d h z y A,Z,doublePort d h z x B,X]

def petals (h : Bool) (s x y z : Ink) : Account :=
  enter (!h) y (enter (!h) x (enter (!h) z (fun k => k h s)))

def twelveTags (A B C X Y Z : Port) : Rows :=
  [C.tag,Y.tag,A.tag, B.tag,X.tag,C.tag, A.tag,Z.tag,B.tag, A.tag,B.tag,C.tag]

theorem Build.hex (k : Build d [A,B,C] (fun f => f h s₀) [A.tag,B.tag,C.tag])
    (e : Angle (!h) A Z B) (g : Angle (!h) B X C) (j : Angle (!h) C Y A)
    (p : X.power = toll d (!h) x₀ X) (q : Y.power = toll d (!h) y₀ Y)
    (r : Z.power = toll d (!h) z₀ Z) :
    Build d (Frame.hex d h x₀ y₀ z₀ A B C X Y Z) (petals h s₀ x₀ y₀ z₀)
      (twelveTags A B C X Y Z) := by
  let a := plus d (!h) z₀ A
  let b := plus d (!h) z₀ B
  have u := Build.turn (R:=[a,Z]) (W:=[b,C]) (k.rise e r)
  have w := Build.rise (A:=b) (C:=C) (R:=[a,Z]) u (B:=X) ⟨g.ab,g.ac⟩ p
  let b' := plus d (!h) x₀ b
  let c := plus d (!h) x₀ C
  have v := Build.turn (R:=[b',X]) (W:=[c,a,Z]) w
  exact Build.rise (A:=c) (C:=a) (R:=[Z,b',X]) v (B:=Y) ⟨j.ab,j.ac⟩ q

namespace Net
variable {T : Net F}

theorem cap_snd (T : Net F) (a : Ray) : (T.cap a).2 = !a.2 := by simp [cap]
theorem wing_snd (T : Net F) (a : Ray) : (T.wing a).2 = !a.2 := by simp [wing,cap]
theorem cap_cell (T : Net F) (a : Ray) :
    T.cell a.rev = Tile.mk a.rev (T.wing a) (T.cap a) (T.ink a.rev) := rfl

theorem rev_ne (a : Ray) : a.rev ≠ a := by
  intro k
  have v := congrArg Prod.snd k
  simp at v

namespace Triple
variable (g : T.Triple a b c)
include g
theorem old_hex :
    T.Hole (hex d a.2 (T.ink b.rev) (T.ink c.rev) (T.ink a.rev)
      (T.port a) (T.port b) (T.port c) (T.port (T.cap b)) (T.port (T.cap c)) (T.port (T.cap a)))
      [T.wing c,T.cap c,T.wing a,T.cap a,T.wing b,T.cap b]
      (petals a.2 (T.ink a) (T.ink b.rev) (T.ink c.rev) (T.ink a.rev))
      (twelveTags (T.port a) (T.port b) (T.port c) (T.port (T.cap b)) (T.port (T.cap c))
        (T.port (T.cap a))) := by
  have k := Hole.seed g.first
  have rc : (T.cell a).loop = [a,b,c] := by simp [cell,loop,g.2.1,g.2.2.1]
  rw [rc,map_cons,map_cons,map_cons,map_nil,map_cons,map_cons,map_cons,map_nil] at k
  have t : a.rev ∉ [a,b,c] := by
    simp [rev_ne,g.other_sign,show a.rev ≠ c by
      intro e
      have x := congrArg Prod.snd e
      rw [Ray.rev_snd,g.rotate.rotate.same] at x
      simp at x]
  have l := k.rise t (T.cap_cell a) (T.wing_snd a) rfl
  let u := plus d (!a.2) (T.ink a.rev) (T.port a)
  let v := plus d (!a.2) (T.ink a.rev) (T.port b)
  have w := Hole.turn (R:=[u,T.port (T.cap a)]) (W:=[v,T.port c])
    (L:=[T.wing a,T.cap a]) (M:=[b,c]) rfl l
  have y : b.rev ∉ [b,c,T.wing a,T.cap a] := by
    simp [rev_ne,g.rotate.other_sign,g.away.1,g.away.2]
  have m := Hole.rise (A:=v) (C:=T.port c) (R:=[u,T.port (T.cap a)]) w y (T.cap_cell b)
    ((T.wing_snd b).trans (congrArg Bool.not g.same.symm)) rfl
  let v' := plus d (!a.2) (T.ink b.rev) v
  let o := plus d (!a.2) (T.ink b.rev) (T.port c)
  have n := Hole.turn (R:=[v',T.port (T.cap b)]) (W:=[o,u,T.port (T.cap a)])
    (L:=[T.wing b,T.cap b]) (M:=[c,T.wing a,T.cap a]) rfl m
  have q : c.rev ∉ [c,T.wing a,T.cap a,T.wing b,T.cap b] := by
    simp [rev_ne,g.rotate.away.1,g.rotate.away.2,g.rotate.rotate.apart.1,g.rotate.rotate.apart.2]
  exact Hole.rise (A:=o) (C:=u) (R:=[T.port (T.cap a),v',T.port (T.cap b)])
    (e:=c) (c:=T.wing a) (L:=[T.cap a,T.wing b,T.cap b]) n q (T.cap_cell c)
    ((T.wing_snd c).trans (congrArg Bool.not g.rotate.rotate.same)) rfl

end Triple

end Net
end Crown.Frame
