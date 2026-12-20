import Crown.PatchBound
/-! Finite summation on rays. -/
namespace Crown.Frame
open List Col
open Class12 (D Row Rows Paint par par_perm Integral Exact roll roll_perm
  Motion Rotates Rotations on_set injective_on map_extends nodup_cons_parts
  row_sub allperm par_point par_map par_xor par_agree)
variable {d : Job} {F : Frame d} {u : F.Names} {P Q : Rows} {r s : Row} {n : Int}

namespace Net
variable {T : Net F} {i j : D}
variable {a b c : Ray}

noncomputable section
open Classical


def byFace (T : Net F) (w : Ray -> Int) (a : Ray) :=
  w a + w (T.rimRay a) + w (T.side a)

def byFour (T : Net F) (w : Ray -> Int) (a : Ray) :=
  w a + w (T.spin a) + w (T.spin (T.spin a)) + w (T.prev a)

theorem total_rim (T : Net F) (w : Ray -> Int) :
    T.total (fun a => w (T.rimRay a)) = T.total w := T.total_side2 w

theorem total_prev (T : Net F) (w : Ray -> Int) :
    T.total (fun a => w (T.prev a)) = T.total w :=
  (T.total_rev (fun a => w (T.rimRay a))).trans (T.total_rim w)

theorem total_cap (T : Net F) (w : Ray -> Int) :
    T.total (fun a => w (T.cap a)) = T.total w :=
  (T.total_rev (fun a => w (T.side a))).trans (T.total_side w)

theorem total_face (T : Net F) (w : Ray -> Int) :
    T.total (T.byFace w) = 3*T.total w := by
  unfold byFace
  rw [total_add,total_add,total_rim,total_side]
  omega

theorem total_four (T : Net F) (w : Ray -> Int) :
    T.total (T.byFour w) = 4*T.total w := by
  unfold byFour
  rw [total_add,total_add,total_add,total_spin,total_twice,total_prev]
  omega

theorem Triple.byFace_next (g : T.Triple a b c) (w : Ray -> Int) :
    T.byFace w b=T.byFace w a := by
  rw [byFace,byFace,g.rim,g.2.1,g.rotate.rim,g.2.2.2];omega

theorem byFour_next (ha : T.ok a) (v : T.val a=4) (w : Ray -> Int) :
    T.byFour w (T.spin a)=T.byFour w a := by
  rw [byFour,byFour,prev_spin ha,prev4 ha v];omega

theorem zero_total (T : Net F) : T.total (fun _ => 0)=0 := by
  rw [total];induction T.rays <;> simp_all

theorem total_le {w v : Ray -> Int} (h : ∀ a, T.ok a -> w a ≤ v a) :
    T.total w ≤ T.total v := sum_less (fun a m => h a (in_rays.mp m))

theorem total_pos {w : Ray -> Int} (h : ∀ a, T.ok a -> 0 ≤ w a) :
    0 ≤ T.total w := (T.zero_total ▸ (total_le (w:=fun _ => 0) h))

theorem face_pos {w : Ray -> Int} (h : ∀ a, T.ok a -> 0 ≤ T.byFace w a) :
    0 ≤ T.total w := by
  have m := total_pos h
  rw [total_face] at m;omega

theorem byFace_add (T : Net F) (w v : Ray -> Int) (a : Ray) :
    T.byFace (fun a => w a+v a) a=T.byFace w a+T.byFace v a := by
  simp only [byFace];omega
end


end Net
end Crown.Frame
