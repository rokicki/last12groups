import Crown.Kind
/-! Oriented steps between midpoints on a triangle. -/
namespace Crown.Frame
open List Col
open Class12 (D Row Rows Paint par par_perm Integral Exact roll roll_perm
  Motion Rotates Rotations on_set injective_on map_extends nodup_cons_parts
  row_sub allperm par_point par_map par_xor par_agree)
variable {d : Job} {F : Frame d} {u : F.Names} {P Q : Rows} {r s : Row} {n : Int}

def way (d : Job) (h : Bool) (i : Col) (s : Ink) : Int :=
  if h then -entry d s i else entry d s i

theorem way_neg (d : Job) (h : Bool) (i : Col) (s : Ink) :
    way d (!h) i s = -way d h i s := by
  cases h <;> simp [way]

theorem way_diff (d : Job) (h : Bool) (i : Col) (s t : Ink) :
    way d h i (mate i t) - way d h i s = way d h i (mate i s) - way d h i t := by
  have e := mate_sum d i s
  have f := mate_sum d i t
  cases h <;> simp [way] <;> omega

theorem go_undo (F : Frame d) (g : F.G) (i : Col) (n : Int) :
    F.go (F.go g i n) i (-n) = g := by
  rw [F.add,Int.add_right_neg,F.zero]

theorem go_inv {g h : F.G} {i : Col} {n : Int} (v : F.go g i n = h) :
    F.go h i (-n) = g := by rw [<-v,go_undo]

theorem go_switch (F : Frame d) (g : F.G) (i : Col) (m n : Int) :
    F.go (F.go g i m) i (n-m) = F.go g i n := by
  rw [F.add,show m+(n-m)=n by omega]

theorem go_rotate (F : Frame d) {i j k : Col} {a b c : Int}
    (h : ∀ g, F.go (F.go (F.go g i a) j b) k c = g) (g : F.G) :
    F.go (F.go (F.go g j b) k c) i a = g := by
  have w := h (F.go g i (-a))
  rw [F.add,Int.add_left_neg,F.zero] at w
  rw [w,F.add,Int.add_left_neg,F.zero]

theorem go_turn (F : Frame d) (s : Ink) (i : Col) (g : F.G) :
    F.go (F.go (F.go g i (entry d s i)) (succ i) (entry d s (succ i)))
      (pred i) (entry d s (pred i)) = g := by
  cases i with
  | x => exact F.row g s
  | y => exact go_rotate F (fun k => F.row k s) g
  | z => exact go_rotate F (go_rotate F (fun k => F.row k s)) g

theorem go_back (F : Frame d) (s : Ink) (i : Col) (g : F.G) :
    F.go (F.go (F.go g i (-entry d s i)) (pred i) (-entry d s (pred i)))
      (succ i) (-entry d s (succ i)) = g := by
  have h := go_turn F s (succ i)
    (F.go (F.go (F.go g i (-entry d s i)) (pred i) (-entry d s (pred i)))
      (succ i) (-entry d s (succ i)))
  simp only [succ_succ,pred_succ,F.add,Int.add_left_neg,F.zero] at h
  exact h.symm

namespace Net
variable {T : Net F} {a b : Ray}

theorem way_triangle (ha : T.ok a) (s : Ink) (g : F.G) :
    F.go (F.go (F.go g (T.base a) (way d a.2 (T.base a) s))
      (T.base (T.side a)) (way d a.2 (T.base (T.side a)) s))
      (T.base (T.side (T.side a))) (way d a.2 (T.base (T.side (T.side a))) s) = g := by
  rw [corner ha,side_base ha,across]
  cases a.2
  · exact go_turn _ _ _ _
  · exact go_back _ _ _ _

def Aligned (T : Net F) (s : Ray -> Ink) (g : Ray -> F.G) (a : Ray) :=
  F.go (g a) (T.base a) (way d a.2 (T.base a) (s a)) = g (T.side a)

theorem true_step (ha : T.ok a) : T.Aligned T.ink T.center a := step_ray ha

theorem third_step {s : Ray -> Ink} {g : Ray -> F.G}
    (h : ∀ a, T.ok a -> s (T.side a) = s a) (ha : T.ok a)
    (e : T.Aligned s g (T.side a)) (f : T.Aligned s g (T.side (T.side a))) :
    T.Aligned s g a := by
  have k := way_triangle ha.side (s a) (g (T.side a))
  unfold Aligned at *
  rw [h _ ha,side_snd] at e
  rw [h _ ha.side,h _ ha,side_snd,side_snd,third ha] at f
  rwa [side_snd,e,f,third ha] at k

end Net
end Crown.Frame
