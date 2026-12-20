import Crown.Truncate
/-! Membership of a vertex in a triangle and the unique possible
four controlling its label. -/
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
variable {A B : List Tile} {t : Tile}
variable {X V : Paint} {π : Ray -> Ray}

variable {L M : Loop} {k : Nat} {U : Net F}

noncomputable section
def Touch (T : Net F) (a : Ray) (r : Row) :=
  r=T.home a ∨ r=T.home (T.side a) ∨ r=T.home a.rev

theorem touch_turn (ha : T.ok a) : T.Touch (T.side a) r ↔ T.Touch a r := by
  rw [Touch,Touch,next_vertex ha,rev_side,spin_home ha]
  grind

theorem touch_at (T : Net F) (a : Ray) : T.Touch a (T.home a) := Or.inl rfl
theorem touch_far (T : Net F) (a : Ray) : T.Touch a (T.home a.rev) := Or.inr (Or.inr rfl)

theorem Touch.mem (ha : T.ok a) (h : T.Touch a r) : r ∈ T.Z := by
  rcases h with rfl|rfl|rfl
  · exact ha.here.1
  · exact ha.side.here.1
  · exact ha.rev.here.1

theorem touch_unique (ha : T.ok a) (f : T.Touch a r) (g : T.Touch a s)
    (e : deg r=4) (k : deg s=4) : r=s := by
  have j : T.val (T.side a) = 4 -> T.val a.rev ≠ 4 := by
    intro b
    rw [val,<-next_vertex ha]
    exact one_small ha.side b
  rcases f with rfl|rfl|rfl <;> rcases g with rfl|rfl|rfl <;>
    first | rfl | exact absurd k (no_two ha e) | exact absurd e (no_two ha k) |
    exact absurd k (one_small ha e) | exact absurd e (one_small ha k) |
    exact absurd k (j e) | exact absurd e (j k)

theorem touch_neighbor (ha : T.ok a) (h : T.Touch a r) (k : r ≠ T.home a) :
    ∃ b, T.ok b ∧ T.home b = T.home a ∧ T.home b.rev = r := by
  rcases h with h|rfl|rfl
  · exact False.elim (k h)
  · exact ⟨T.spin a,ha.spin,spin_home ha,rfl⟩
  · exact ⟨a,ha,rfl,rfl⟩

theorem Pick.at_vertex (S : Pick T) (ha : T.ok a) (f : T.Touch a r) (y : S.which r) :
    S.label a = mate (T.col r) (T.ink a) := by
  rcases f with rfl|rfl|rfl
  · rw [home_color ha];exact S.labeled y
  · rw [home_color ha.side];exact S.labeled_side ha y
  · rw [home_color ha.rev];exact S.labeled_rev ha y

theorem Pick.force (S : Pick T) (_ha : T.ok a) (k : S.label a ≠ T.ink a) :
    ∃ r, T.Touch a r ∧ S.which r := by
  apply Classical.byContradiction
  intro e
  exact k (S.keep (fun u => e ⟨_,T.touch_at a,u⟩) (fun u => e ⟨_,T.touch_far a,u⟩)
    (fun u => e ⟨_,Or.inr (Or.inl rfl),u⟩))

theorem Pick.changed (S : Pick T) (ha : T.ok a) (f : T.Touch a r)
    (e : deg r=4) : S.label a ≠ T.ink a ↔ S.which r := by
  constructor
  · intro k
    obtain ⟨s,u,t⟩ := S.force ha k
    exact (touch_unique ha u f (S.can _ (u.mem ha) t).1 e) ▸ t
  · intro y
    rw [S.at_vertex ha f y]
    exact mate_diff _ _

theorem two_modes {l : Ink} (ha : T.ok a) (f : T.Touch a r) (e : deg r=4)
    (v : T.showAt a l) :
    l=T.ink a ∨ T.Can r ∧ l=mate (T.col r) (T.ink a) := by
  obtain ⟨S,rfl⟩ := v
  by_cases b : S.label a = T.ink a
  · exact Or.inl b
  have k := (S.changed ha f e).mp b
  exact Or.inr ⟨S.can _ (f.mem ha) k,S.at_vertex ha f k⟩

theorem agree_label (S Q : Pick T) (ha : T.ok a) (h : T.Touch a r) (e : deg r=4)
    (k : S.label a = Q.label a) : S.which r ↔ Q.which r := by
  rw [<-S.changed ha h e,<-Q.changed ha h e,k]
end

end Net
end Crown.Frame
