import Five.Rose
/-! Matching two records across one shared edge. Neither orientation
of a record is prescribed. The two incident tones tell them apart. -/
namespace Crown.Frame.Sight
open List Col
variable {α : Type} {u v : Nat} {c : Col} {s t : Tone}

def portAt (u : Nat) (i : Col) (h : Bool) (s : Tone) (g : Rose) :=
  if s = Star.now g.center then u else addr u (spoke i h)

def joinAt (u : Nat) (i : Col) (h : Bool) (s : Tone) (g : Rose) :=
  g.notes (portAt u i h s g) (nextCol h i) (!h)

def combined (p q : Rose) :=
  clash (p.notes 0 .x true ++ joinAt 0 .x true (Star.now p.center) q) (some [0])

end Crown.Frame.Sight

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

open Sight
variable {i0 : Col}
variable {sense : Bool} {axis : Col}

variable {m : Chamber T} {u : Nat} {i : Col} {g p q : Rose}

theorem offer_has_self (ha : T.ok a) : (T.offer a).has (T.ink a) := by
  simpa only [room_read ha,room_ink ha] using ha.room.contains

theorem different_lists (ha : T.ok a) : ¬ (T.offer a.rev).has (T.ink a) := by
  by_cases v : T.val a = 4
  · rw [offer_there ha.rev (by simpa using v),Ray.rev_rev,twin_has]
    exact fun h => h.elim (diff_rev ha).symm (mate_diff _ _)
  by_cases w : T.val a.rev = 4
  · rw [offer_here ha.rev w,Ray.rev_rev,twin_has]
    exact fun h => h.elim (diff_rev ha).symm (mate_diff _ _)
  exact offer_distinct ha ⟨v,w⟩ _ (offer_has_self ha)

theorem offer_ne (ha : T.ok a) (axis : Col) :
    dye (inv axis) (T.offer a) ≠ dye (inv axis) (T.offer a.rev) := by
  intro e
  have t := (dye_fixed (inv axis) _ _).trans (offer_has_self ha)
  rw [e,dye_fixed] at t
  exact different_lists ha t

theorem view_ne (ha : T.ok a) (axis : Col) (dir : Bool) :
    dye (inv axis) (T.viewTone dir a) ≠ dye (inv axis) (T.viewTone dir a.rev) := by
  cases dir
  · simpa [viewTone] using (offer_ne ha axis).symm
  · exact offer_ne ha axis

theorem Admits.join {other : Bool} (e : T.Admits axis other a.rev g)
    (ha : T.ok a) (l : (T.world axis).locate m u = ha.front sense)
    (k : T.base a = Sight.rot axis i) :
    Truth (T.world axis) m
      (joinAt u i a.2 (dye (inv axis) (T.viewTone sense a)) g) := by
  refine e.notes ha.rev ?_ (at_next ha k)
  rw [portAt,e.1,view_now ha.rev]
  rcases (by decide : ∀ b t : Bool, b=t ∨ b=(!t)) other sense with rfl|rfl
  · rw [ite_eq_right (view_ne ha _ _)]
    exact rev_locate ha l k
  · rw [viewTone_rev,Bool.not_not,ite_eq_left rfl,front_rev,Bool.not_not]
    exact l

theorem Admits.pair {T : Net five} {other : Bool}
    (e : T.Admits (T.base a) sense a p)
    (f : T.Admits (T.base a) other a.rev q)
    (ha : T.ok a) (h : a.2 = true) : Sight.combined p q = false := by
  have k := e.notes ha (m:=ha.front sense) (u:=0) (World.base _ _) (i:=Col.x) rfl
  have j := f.join ha (m:=ha.front sense) (u:=0) (World.base _ _) (i:=Col.x) rfl
  rw [h] at k j
  rw [Sight.combined,e.1,view_now ha]
  exact safe_view (truth_append.mpr ⟨k,j⟩) _

end


end Net
end Crown.Frame
