import Crown.Turnover
/-! The octahedron comparison at a triangle, allowing simultaneous flips. -/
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

noncomputable section
def oct (T : Net F) (a : Ray) := T.showAt a.rev (mate (T.base (T.side a)) (T.ink a))
def octLabel (T : Net F) (a : Ray) :=
  T.ink a.rev = mate (T.base (T.side a)) (T.ink a)

def Neighbors (T : Net F) (a b c : Ray) :=
  [T.home a,T.home b,T.home c]
def Around (T : Net F) (a b c : Ray) :=
  T.Neighbors (T.cap b) (T.cap c) (T.cap a)

def Before (A B C X Y Z : Row) : Rows :=
  [C,Y,A, B,X,C, A,Z,B, A,B,C]

def OctTest (T : Net F) (a b c : Ray) : Prop :=
  let A := T.home a
  let B := T.home b
  let C := T.home c
  let X := T.home (T.cap b)
  let Y := T.home (T.cap c)
  let Z := T.home (T.cap a)
  ∃ D, T.heap.Perm (Before A B C X Y Z ++ D) ∧ ¬ Ahead T.heap (Before X Y Z A B C ++ D)

namespace Triple
variable (g : T.Triple a b c)
include g

theorem new_hex (u : T.octLabel a) (v : T.octLabel b) (w : T.octLabel c) :
    Build d (hex d a.2 (T.ink b.rev) (T.ink c.rev) (T.ink a.rev)
      (T.port a) (T.port b) (T.port c) (T.port (T.cap b)) (T.port (T.cap c)) (T.port (T.cap a)))
      (petals a.2 (T.ink a) (T.ink b.rev) (T.ink c.rev) (T.ink a.rev))
      (twelveTags (T.port (T.cap b)) (T.port (T.cap c)) (T.port (T.cap a))
        (T.port a) (T.port b) (T.port c)) := by
  have vn : T.ink b.rev = mate (T.base a) (T.ink a) := by
    rw [v,g.2.2.2,g.label]
  have wn : T.ink c.rev = mate (T.base b) (T.ink a) := by
    rw [w,g.2.2.1,g.rotate.label,g.label]
  have un : T.ink a.rev = mate (T.base c) (T.ink a) := by rw [u,g.2.1]
  rw [vn,wn,un]
  apply flipped_hex (g.angle rfl) g.rotate.other g.rotate.rotate.other g.other
  · rfl
  · simp [port,toll,<-g.same,g.label]
  · simp [port,toll,g.rotate.rotate.same,g.rotate.label,g.label]
  · simp [port,toll,cap,side_ink g.middle.rev,vn,<-g.same]
  · simp [port,toll,cap,side_ink g.last.rev,wn,g.rotate.rotate.same]
  · simp [port,toll,cap,side_ink g.first.rev,un]

theorem actual (t : T.Best) (u : T.octLabel a) (v : T.octLabel b) (w : T.octLabel c) :
    T.OctTest a b c :=
  g.old_hex.tie t (g.new_hex u v w) (fun _ => rfl)

theorem apply_oct (t : T.Best) (p : T.plain a) (u : T.oct a) (v : T.oct b) (w : T.oct c) :
    T.OctTest a b c := by
  let o : Col -> Ray := fun i => match i with
    | .x => a.rev | .y => b.rev | .z => c.rev
  let f : Col -> Ink := fun i => mate (T.base (T.side (o i).rev)) (T.ink (o i).rev)
  have h : ∀ i, T.ok (o i) := by
    rintro (_|_|_)
    · exact g.first.rev
    · exact g.middle.rev
    · exact g.last.rev
  have r := plain.side g.first p
  rw [g.2.1] at r
  have q := plain.side g.last r
  rw [g.2.2.1] at q
  have z : ∀ i, T.free (o i) := by
    rintro (_|_|_)
    · exact p.1.rev
    · exact q.1.rev
    · exact r.1.rev
  have s : ∀ i, T.showAt (o i) (f i) := by
    rintro (_|_|_) <;> simp only [o,f,Ray.rev_rev] <;> assumption
  have k : ∀ i j, T.home (T.side (o i)) = T.home (T.side (o j)) -> i=j := by
    rintro (_|_|_) (_|_|_) e <;> try rfl
    · exact absurd e g.cap_diff
    · exact absurd e.symm g.rotate.rotate.cap_diff
    · exact absurd e.symm g.cap_diff
    · exact absurd e g.rotate.cap_diff
    · exact absurd e g.rotate.rotate.cap_diff
    · exact absurd e.symm g.rotate.cap_diff
  obtain ⟨S,y⟩ := realize o f h z s k
  have e (i : Col) (l : Ray) (a0 : o i = l.rev) (b0 : T.ok l) (c0 : T.plain l) :
      S.recolor.octLabel l := by
    change S.recolor.ink l.rev = mate (T.base (T.side l)) (S.recolor.ink l)
    have m := y i
    simp only [f,a0,Ray.rev_rev] at m
    rw [S.new_ink,S.new_ink,c0.fixed b0 S,m]
  exact actual (T:=S.recolor) g (t.recolor S) (e .x _ rfl g.first p)
    (e .y _ rfl g.middle q) (e .z _ rfl g.last r)
end Triple
end

end Net
end Crown.Frame
