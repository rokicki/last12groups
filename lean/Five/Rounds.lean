import Five.Choices

/-! Circular lists of neighbor choices at low centers. The layers are
formed once, before walking through the possibilities. -/
namespace Crown.Frame.Sight
open List Col
variable {α : Type} {u v : Nat} {c : Col} {s t : Tone}

open Class12 (roll)

structure Stage where
  h : Bool
  w : Star
  deriving Repr, Inhabited, DecidableEq, Hashable

def Stage.next (p : Stage) : Stage := ⟨!p.h,roll p.w⟩
def Stage.prev (p : Stage) : Stage := ⟨!p.h,unroll p.w⟩

def Stage.who (p : Stage) (m : Catalog) (B : Bans) := optionsAt m B p.h p.w
def Stage.more (p : Stage) (x y : Star) :=
  if p.w.length=4 then outerAt p.w x y else [Tone.one .o]

structure Site where
  near : Star
  out : Tone
  deriving Inhabited, Repr, DecidableEq, Hashable

structure Low where
  core : Star
  sites : List Site
  deriving Inhabited, Repr, DecidableEq, Hashable

def Low.rose (p : Low) : Rose := ⟨p.core,p.sites.map Site.near⟩

abbrev Layer := List (Site × Star)
def stageAt (m : Catalog) (B : Bans) (p : Stage) : Layer :=
  (p.who m B).flatMap fun v =>
  (p.next.who m B).flatMap fun u =>
  if adjAt B p.h p.w v u then (p.more v u).map (fun t => (⟨v,t⟩,u)) else []

def runs (first : Star) : Star → List Layer → List (List Site)
  | v, [] => if v = first then [[]] else []
  | v, l::r => l.flatMap fun c =>
    if c.1.near = v then (runs first c.2 r).map (cons c.1) else []

def lowCases (m : Catalog) (B : Bans) (w : Star) :=
  let p : Stage := ⟨true,w⟩
  let layers := (walk Stage.next p w.length).map (stageAt m B)
  (p.who m B).flatMap fun v => (runs v v layers).map (Low.mk w)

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

variable {m : Catalog}

def stage (T : Net F) (dir : Bool) (a : Ray) : Stage :=
  ⟨a.2,T.viewStar (T.base a) dir a⟩

def sitAt (T : Net F) (dir : Bool) (a : Ray) : Sight.Site :=
  ⟨(T.viewEnd (T.base a) dir a.rev).star,if T.val a=4 then
    dye (inv (T.base a)) (T.viewOuter dir a) else .one .o⟩

theorem stage_next (ha : T.ok a) (dir : Bool) :
    (T.stage dir a).next = T.stage dir (T.sweep dir a) := by
  rw [stage,stage,Stage.next,view_shift ha,sweep_base ha,sweep_snd]

theorem stage_prev (ha : T.ok a) (dir : Bool) :
    (T.stage dir a).prev = T.stage dir (T.sweep (!dir) a) := by
  rw [stage,stage,Stage.prev,view_backward ha,sweep_base ha,sweep_snd]

theorem legal_site (c : listTest m) (t : T.Best) (g : T.Avoids B)
    (ha : T.ok a) (dir : Bool) :
    (T.sitAt dir a,(T.sitAt dir (T.sweep dir a)).near) ∈ stageAt m B (T.stage dir a) := by
  rw [stageAt,stage_next ha]
  refine over_cases (option_at c t g ha dir) (over_cases (option_at c t g (ha.sweep dir) dir) ?_)
  rw [sweep_base ha]
  have f := adj_at t g ha dir
  unfold stage sitAt
  simp only [sweep_base ha,afterEnd] at f ⊢
  rw [ite_eq_left f]
  apply mem_map.mpr
  refine ⟨_,?_,rfl⟩
  simp only [Stage.more,view_len]
  split
  next v => exact outer_at ha v dir
  · exact mem_cons_self

theorem seated_runs (c : listTest m) (t : T.Best) (g : T.Avoids B)
    (ha : T.ok a) (dir : Bool) (k : Nat) (b : Ray)
    (z : advance (T.sweep dir) a k = b) :
    (walk (T.sweep dir) a k).map (T.sitAt dir) ∈
      runs (T.sitAt dir b).near (T.sitAt dir a).near
        ((walk Stage.next (T.stage dir a) k).map (stageAt m B)) := by
  induction k generalizing a with
  | zero =>
    change a=b at z
    subst b
    simp [walk,runs]
  | succ n ih =>
    rw [walk,map_cons,walk,map_cons,runs,stage_next ha]
    apply over_cases (legal_site c t g ha dir)
    rw [ite_eq_left rfl]
    exact mem_map_of_mem (ih (ha.sweep dir) (by rw [advance_self];exact z))

def actualLow (T : Net F) (dir : Bool) (a : Ray) : Low :=
  ⟨T.viewStar (T.base a) dir a,(T.course dir a).map (T.sitAt dir)⟩

theorem actual_cases (c : listTest m) (t : T.Best) (g : T.Avoids B)
    (ha : T.ok a) (h : a.2 = true) (dir : Bool) :
    T.actualLow dir a ∈ lowCases m B (T.viewStar (T.base a) dir a) := by
  have e := (reading (course_closes ha dir)
    ((course_perm _ _ _).symm.subset (ring_here ha))).2
  rw [course_length] at e
  have k := seated_runs c t g ha dir _ _ e
  rw [actualLow,course_walk ha]
  rw [lowCases,view_len,← h]
  exact over_cases (option_at c t g ha dir) (mem_map_of_mem k)

end


end Net
end Crown.Frame
