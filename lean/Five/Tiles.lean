import Five.Shores

/-! Three neighbors determine the current spoke. Only the mask
depends on adding degree tags to the neighbors. -/
namespace Crown.Frame.Sight
open List Col
variable {α : Type} {u v : Nat} {c : Col} {s t : Tone}

open Class12 (roll)


def Low.shift (g : Low) : Low := ⟨roll g.core,roll g.sites⟩
def Low.prev (g : Low) : Low := ⟨unroll g.core,unroll g.sites⟩
def Low.site (g : Low) := Crown.Frame.head g.sites
def Low.fromPos (g : Low) (n : Nat) := advance Low.shift g n
def Low.n (g : Low) := g.core.length

def Low.sample (g : Low) (l b r : Bool) :=
  lowFrame g.core ⟨g.prev.site.near,l⟩ ⟨g.site.near,b⟩ ⟨g.shift.site.near,r⟩
    g.prev.site.out g.site.out

def Low.bare (g : Low) (h : Bool) := (g.sample false false false).normal h

theorem normal_key {p q : Edge} (e : p.key=q.key) (h : Bool) :
    (p.normal h).key = (q.normal h).key := by
  have d : (p.direct h).key = (q.direct h).key := by
    cases h
    · simp only [Edge.key,Key.mk.injEq] at e
      simp only [Edge.direct,Bool.false_eq_true,↓reduceIte,Edge.key,Edge.reverse,Edge.tint,
        Wing.next,Wing.prev,Wing.tint,e.1,e.2.1,e.2.2.1,e.2.2.2.1,e.2.2.2.2.1,
        e.2.2.2.2.2.1,e.2.2.2.2.2.2.1,e.2.2.2.2.2.2.2]
    · exact e
  -- Use just the fields of the key after normalization.
  have f (u v : Edge) (d : u.key=v.key) : u.canon.key = v.canon.key := by
    simp only [Edge.key,Key.mk.injEq] at d
    rw [Edge.canon,Edge.canon,d.2.2.2.2.1,d.2.2.2.2.2.1]
    split <;> simp only [Edge.key,Edge.mirror,Wing.mirror,d.1,d.2.1,d.2.2.1,d.2.2.2.1,
      d.2.2.2.2.1,d.2.2.2.2.2.1,d.2.2.2.2.2.2.1,d.2.2.2.2.2.2.2]
  exact f _ _ d

theorem bare_key (g : Low) (h l b r : Bool) :
    (g.bare h).key = ((g.sample l b r).normal h).key := by
  exact normal_key (by rfl) h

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


theorem actual_shift (ha : T.ok a) (dir : Bool) :
    (T.actualLow dir a).shift = T.actualLow dir (T.sweep dir a) := by
  rw [actualLow,actualLow,Low.shift,sweep_base ha,view_shift ha,course_sweep ha,Class12.roll_map]

theorem actual_prev (ha : T.ok a) (dir : Bool) :
    (T.actualLow dir a).prev = T.actualLow dir (T.sweep (!dir) a) := by
  rw [actualLow,actualLow,Low.prev,sweep_base ha,view_backward ha,course_backward ha,unroll_map]

theorem actual_site (ha : T.ok a) (dir : Bool) :
    (T.actualLow dir a).site = T.sitAt dir a := course_head ha dir _

def heavyAt (T : Net F) (a : Ray) : Bool := decide (10 ≤ T.val a.rev)

theorem actual_sample (ha : T.ok a) (v : T.val a ≤ 6) (dir : Bool) :
    (T.actualLow dir a).sample (T.heavyAt (T.sweep (!dir) a)) (T.heavyAt a)
      (T.heavyAt (T.sweep dir a)) = T.edgeView (T.base a) dir a := by
  rw [Low.sample,actual_shift ha,actual_prev ha,actual_site ha,actual_site (ha.sweep _),
    actual_site (ha.sweep _)]
  simp only [sitAt,sweep_base ha,sweep_val ha]
  apply low_view ha v
  intro q _
  simp only [ite_eq_left q,outer_before ha dir, and_self]

theorem actual_bare (ha : T.ok a) (v : T.val a ≤ 6) (dir : Bool) :
    ((T.actualLow dir a).bare a.2).key = (T.identifier a).key := by
  rw [← common ha dir,← actual_sample ha v,bare_key]

theorem actual_rose (ha : T.ok a) (dir : Bool) :
    T.Admits (T.base a) dir a (T.actualLow dir a).rose := by
  refine ⟨rfl,fun b => (T.sitAt dir b).near,?_,?_⟩
  · rw [actualLow,Low.rose,map_map];rfl
  · intro b h
    have k := course_mem ha h
    simp only [sitAt,same_origin k.1 ha k.2,viewEnd]
    split
    · exact Or.inr rfl
    · exact Or.inl rfl

end


end Net
end Crown.Frame
