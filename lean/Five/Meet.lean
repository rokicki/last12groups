import Five.Gathering

/-! The overlay and single-spoke extensions reject no actual group. -/
namespace Crown.Frame.Sight
open List Col
variable {α : Type} {u v : Nat} {c : Col} {s t : Tone}

open Class12 (roll)


variable {β : Type} {l : List α} {k : Nat}
theorem peek_map [Inhabited α] [Inhabited β] (f : α → β) (h : k < l.length) :
    peek (l.map f) k = f (peek l k) := by
  rw [peek_eq (by simp [h]),peek_eq h,getElem_map]

theorem peek_mem [Inhabited α] (h : k < l.length) : peek l k ∈ l := by
  rw [peek_eq h];exact getElem_mem _

theorem peek_pair [Inhabited α] [Inhabited β] {s : List β}
    (h : k < l.length) (u : k < s.length) :
    (peek l k,peek s k) ∈ l.zip s := by
  have j : k < (l.zip s).length := by rw [length_zip];omega
  have v := getElem_mem j
  rw [getElem_zip] at v
  rw [peek_eq h,peek_eq u]
  exact v

end Crown.Frame.Sight

namespace Crown.Frame
open List Col
open Class12 (D Row Rows Paint par par_perm Integral Exact roll roll_perm
  Motion Rotates Rotations on_set injective_on map_extends nodup_cons_parts
  row_sub allperm par_point par_map par_xor par_agree)
variable {r s : Row}

namespace Net
variable {T : Net five} {i j : D}
variable {a b c : Ray}

noncomputable section
open Classical

open Sight
variable {i0 : Col}
variable {sense : Bool} {axis : Col}

variable {k : Nat} {w : List Nat}

variable {i : Col} {h : Bool} {B : Bans}

variable {H : Hub} {C : Catalog} {d : Dock} {v : Reader} {j : Nat}

theorem IsHub.allowed (q : T.IsHub H) (g : listTest C) (k : braceTest C) :
    badGroup (T.readingsAt H) = false := by
  rw [badGroup,team_flag];exact safe_view (q.together g k) _

theorem IsHub.may_meet (q : T.IsHub H) (g : listTest C) (b : braceTest C)
    (u : j < (T.team H).length) {dir : Bool} {p : Rose}
    (e : T.Admits (T.base (T.positioned (peek (T.team H) j) k).rev) dir
      (T.positioned (peek (T.team H) j) k).rev p) :
    cannotMeet (T.readingsAt H) j k p = false := by
  have h := q.all_docked g b _ (peek_pair u (by rw [← team_length T H]; exact u))
  have t := h.follow e
  simp only [cannotMeet,team_flag]
  apply safe_view
  apply truth_append.mpr
  refine ⟨q.together g b,?_⟩
  rw [readingsAt,peek_map _ u]
  exact t

end


end Net
end Crown.Frame
