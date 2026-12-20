import Five.Meet

/-! Shared lists and completeness obligations. The optional exclusions
are accepted only after checking a conflict or a matching tree. -/
namespace Crown.Frame.Sight
open List Col
variable {α : Type} {u v : Nat} {c : Col} {s t : Tone}

open Class12 (roll)


structure Registry where
  L : Book Low
  D : Book Key
  M : Book Star
  base : List Star
  tab : Catalog
  bans : Bans
  denied : Std.HashSet Nat

namespace Registry
def live (C : Registry) := C.L.indices.filter (fun i => !C.denied.contains i)
def basis (C : Registry) := Std.HashSet.ofList C.base

def extra (C : Registry) :=
  braceTest C.tab && C.basis.contains brick && C.basis.contains little &&
    (C.base.all fun w => decide (w.length ≤ 6) || C.M.hit w) &&
    (C.L.indices.all fun i => !C.denied.contains i || skip (C.L.get i).rose)
end Registry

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

variable {C : Registry} {H : Hub} {v u0 : Reader} {l : List Reader} {j : Nat}


structure Ready (T : Net five) (C : Registry) : Prop where
  best : T.Best
  avoid : T.Avoids C.bans
  all : complete C.basis
  list : listTest C.tab
  low : collect C.base C.tab C.bans C.L
  coded : T.Coded C.D
  more : C.extra

def labelAt (T : Net five) (C : Registry) (v : Reader) := C.L.ix (T.readAt v)
def stripAt (T : Net five) (C : Registry) (v : Reader) := T.tickets C.D v.2 v.1

structure Listed (T : Net five) (C : Registry) (v : Reader) : Prop where
  ok : T.ok v.1
  pos : v.1.2=true
  low : T.val v.1 ≤ 6
  live : T.labelAt C v ∈ C.live
  entry : C.L.get (T.labelAt C v) = T.readAt v

namespace Ready
variable (p : T.Ready C)
include p

theorem extra : braceTest C.tab ∧ brick ∈ C.basis ∧ little ∈ C.basis ∧
    (∀ w ∈ C.base, w.length ≤ 6 ∨ C.M.hit w) ∧
    (∀ i ∈ C.L.indices, C.denied.contains i = false ∨ skip (C.L.get i).rose) := by
  have h := p.more
  simp only [Registry.extra,Bool.and_eq_true,all_eq_true,Bool.or_eq_true,decide_eq_true_eq,
    Bool.not_eq_eq_eq_not,Bool.not_true] at h
  exact ⟨h.1.1.1.1,h.1.1.1.2,h.1.1.2,h.1.2,h.2⟩

theorem brace : braceTest C.tab := p.extra.1

theorem listed (ha : T.AtBasis C.basis sense a) (u : T.val a ≤ 6) :
    T.Listed C (a,sense) := by
  obtain ⟨j,k⟩ := Book.found (identified p.list p.best p.avoid ha u p.low)
  have q := mem_range.mpr j
  refine ⟨ha.1,ha.2.1,u,mem_filter.mpr ⟨q,?_⟩,k⟩
  have l := p.extra.2.2.2.2 _ q
  rw [k,(actual_rose ha.1 sense).allowed ha.1 ha.2.1] at l
  exact congrArg Bool.not (l.resolve_right (by decide))

theorem rectangle (h : T.Rect5 sense a) : T.Listed C (a,sense) :=
  p.listed ⟨h.1,h.2.1,h.2.2.symm ▸ p.extra.2.1⟩ (by rw [rect_six h];decide)

theorem four (h : T.SmallE sense a) : T.Listed C (a,sense) :=
  p.listed ⟨h.1,h.2.1,h.2.2.symm ▸ p.extra.2.2.1⟩ (by rw [little_four h];decide)

theorem team (g : T.IsHub H) (h : v ∈ T.team H) : T.Listed C v := by
  rw [Net.team,mem_append] at h
  rcases h with l|l
  · obtain ⟨_,m,rfl⟩ := mem_map.mp l
    exact p.rectangle (g.rect m)
  · obtain ⟨_,m,rfl⟩ := mem_map.mp l
    exact p.four (g.braced p.list p.brace m)
end Ready

end


end Net
end Crown.Frame
