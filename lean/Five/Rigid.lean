import Five.Tags

/-! Two shapes with a unique starting spoke and sense. -/
namespace Crown.Frame.Sight
open List Col
variable {α : Type} {u v : Nat} {c : Col} {s t : Tone}

open Class12 (roll)


def brick : Star :=
  [⟨.one .o,false⟩,⟨.two .j .j,false⟩,⟨.two .k .k,true⟩,
   ⟨.one .o,false⟩,⟨.two .j .j,false⟩,⟨.two .k .k,true⟩]

def little : Star :=
  [⟨.two .o .o,false⟩,⟨.two .k .k,false⟩,⟨.two .i .i,false⟩,⟨.two .j .j,false⟩]

def rigid (w : Star) : Bool :=
  (range w.length).all fun k =>
    !(forward k) || ((k==0 || !(advance roll w k == w)) &&
      !(mirror (advance roll w k) == w))

theorem rigid_brick : rigid brick := by decide +kernel
theorem rigid_little : rigid little := by decide +kernel

def Low.kind (g : Low) : Nat :=
  if g.core ≠ brick then 0 else
  let b := g.site.near
  let c := g.shift.site.near
  if b = tint .y (roll brick) then
    if c = tint .z brick then 3 else if c.isEmpty then 1 else 0
  else if b.isEmpty && c == tint .z brick then 2 else 0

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


variable {W : Star} {dir : Bool}

def Shape (T : Net F) (W : Star) (sense : Bool) (a : Ray) :=
  T.ok a ∧ a.2=true ∧ T.viewStar (T.base a) sense a = W

abbrev Rect5 (T : Net F) := T.Shape brick
abbrev SmallE (T : Net F) := T.Shape little

theorem Shape.deg (p : T.Shape W sense a) : T.val a = W.length := by
  rw [← p.2.2,view_len]

theorem rect_six (p : T.Rect5 sense a) : T.val a=6 := p.deg
theorem little_four (p : T.SmallE sense a) : T.val a=4 := p.deg

theorem pace_view (ha : T.ok a) (axis : Col) (dir : Bool) (k : Nat) :
    T.viewStar axis dir (T.pace dir a k) = advance roll (T.viewStar axis dir a) k := by
  induction k with
  | zero => rfl
  | succ n ih =>
    change T.viewStar _ _ (T.sweep dir (T.pace dir a n)) = roll _
    rw [view_shift (ha.pace dir n),ih]

theorem Shape.unique (u : T.Shape W sense a) (v : T.Shape W dir b)
    (r : rigid W) (h : T.home a = T.home b) : a=b ∧ sense=dir := by
  obtain ⟨k,w,rfl⟩ := pace_all u.1 v.1 h.symm sense
  have f := (pace_snd u.2.1 T sense k).symm.trans v.2.1
  rw [u.deg] at w
  have e := all_eq_true.mp r k (mem_range.mpr w)
  simp only [f,Bool.not_true,Bool.false_or,Bool.and_eq_true,Bool.or_eq_true,
    Bool.not_eq_eq_eq_not,Bool.not_true,beq_iff_eq,beq_eq_false_iff_ne] at e
  have q := v.2.2
  rw [pace_base u.1] at q
  by_cases s : dir=sense
  · subst dir
    rw [pace_view u.1,u.2.2] at q
    have j := e.1.resolve_right (by simp [q])
    subst k;exact ⟨rfl,rfl⟩
  · have k' : dir=(!sense) := by cases dir <;> cases sense <;> simp_all
    rw [k',← mirror_view (u.1.pace _ _),pace_view u.1,u.2.2] at q
    simp [q] at e

end


end Net
end Crown.Frame
