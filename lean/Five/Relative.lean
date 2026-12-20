import Five.Numbers

/-! The catalog of low neighbors remains complete in every
permitted choice of color coordinates and direction. -/
namespace Crown.Frame.Sight
open List Col
variable {α : Type} {u v : Nat} {c : Col} {s t : Tone}

open Class12 (roll)

def listTest (m : Catalog) :=
  colors.all fun axis => colors.all fun i => signs.all fun h => signs.all fun dir =>
    (lowStars .C5 (rot axis i) h).all fun w =>
      let q := restar (inv axis) dir w
      (choices m (socket i h q)).contains q

end Crown.Frame.Sight

namespace Crown.Frame
open List Col
open Class12 (D Row Rows Paint par par_perm Integral Exact roll roll_perm
  Motion Rotates Rotations on_set injective_on map_extends nodup_cons_parts
  row_sub allperm par_point par_map par_xor par_agree)
variable {F : Frame .C5} {u : F.Names} {P Q : Rows} {r s : Row} {n : Int}

namespace Net
variable {T : Net F} {i j : D}
variable {a b c : Ray}

noncomputable section
open Classical

open Sight
variable {i0 : Col}
variable {sense : Bool} {axis : Col}

variable {k : Nat} {w : List Nat}

variable {i : Col} {h : Bool} {B : Bans}

theorem flank_mark (ha : T.ok a) (dir : Bool) :
    T.val (T.sweep (!dir) a.rev).rev = T.val (T.sweep dir a).rev := by
  rw [← over_flank ha]
  exact sweep_val (ha.sweep dir).rev _

theorem view_socket (ha : T.ok a) (axis : Col) (dir : Bool) (i : Col) :
    socket i a.2 (T.viewStar axis dir a) =
      ⟨i,a.2,T.val a==4,T.val a.rev==4,T.val (T.sweep (!dir) a).rev==4,
        T.val (T.sweep dir a).rev==4,dye (inv axis) (T.viewTone dir a.rev),
        dye (inv axis) (T.viewTone dir a)⟩ := by
  simp only [socket,view_len,view_flag ha,← view_shift ha,← view_backward ha,
    view_flag (ha.sweep _),view_was ha,view_now ha]

theorem opposite_socket (ha : T.ok a) (axis : Col) (dir : Bool) (i : Col) :
    (socket i a.2 (T.viewStar axis dir a)).dual =
      socket (nextCol a.2 i) a.rev.2 (T.viewStar axis dir a.rev) := by
  have g := flank_mark ha (!dir)
  rw [Bool.not_not] at g
  rw [view_socket ha,view_socket ha.rev,Ray.rev_rev,g,flank_mark ha dir]
  rfl

theorem relative_low {m : Catalog} (t : listTest m) (ha : T.ok a) (dir : Bool)
    (k : T.base a = Sight.rot axis i) (u : T.val a ≤ 6) :
    T.viewStar axis dir a ∈ choices m (socket i a.2 (T.viewStar axis dir a)) := by
  have f := short_type ha u
  rw [k] at f
  unfold listTest at t
  have z := all_eq_true.mp (all_eq_true.mp (all_eq_true.mp (all_eq_true.mp
    (all_eq_true.mp t axis (in_colors _)) i (in_colors _)) a.2 (in_signs _))
    dir (in_signs _)) _ f
  rw [← restar_view ha]
  exact contains_iff_mem.mp z

theorem relative_choice {m : Catalog} (t : listTest m) (ha : T.ok a)
    (k : T.base a = Sight.rot axis i) (dir : Bool) :
    (T.viewEnd axis dir a.rev).star ∈ neighbors m (socket i a.2 (T.viewStar axis dir a)) := by
  unfold neighbors
  rw [opposite_socket ha]
  have mark : (socket i a.2 (T.viewStar axis dir a)).mark = (T.val a.rev==4) :=
    view_flag ha _ _
  rw [mark]
  unfold viewEnd
  by_cases l : T.val a.rev ≤ 6
  · rw [ite_eq_left l]
    have q := relative_low t ha.rev dir (at_next ha k) l
    split
    · exact q
    · exact mem_cons_of_mem _ q
  · simp [show T.val a.rev ≠ 4 by omega,l]

end


end Net
end Crown.Frame
