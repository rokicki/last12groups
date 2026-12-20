import Crown.Separate

/-! Labels visible from an edge with neither endpoint a four. -/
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
def free (T : Net F) (a : Ray) := T.val a ≠ 4 ∧ T.val a.rev ≠ 4
def plain (T : Net F) (a : Ray) := T.free a ∧ T.val (T.side a) ≠ 4
def showAt (T : Net F) (a : Ray) (s : Ink) := ∃ S : Pick T, S.label a = s

def keepAll (T : Net F) : Pick T := independent T (fun _ => False) (by simp)

theorem shown (T : Net F) (a : Ray) : T.showAt a (T.ink a) :=
  ⟨T.keepAll,(T.keepAll.keep (fun h => h) (fun h => h) (fun h => h))⟩

theorem free.rev (h : T.free a) : T.free a.rev :=
  ⟨h.2,by rw [Ray.rev_rev];exact h.1⟩

theorem plain.side (ha : T.ok a) (h : T.plain a) : T.plain (T.side a) := by
  unfold plain free
  rw [rev_side,spin_val ha,show T.val (T.side (T.side a)) = T.val a.rev from congrArg deg (next_vertex ha)]
  exact ⟨⟨h.2,h.1.1⟩,h.1.2⟩

theorem show_side (ha : T.ok a) (s : Ink) : T.showAt (T.side a) s ↔ T.showAt a s := by
  unfold showAt
  simp only [Pick.label_side _ ha]

theorem Pick.unmarked (S : Pick T) (ha : T.ok a) (p : T.val a ≠ 4) : ¬ S.onRay a :=
  fun h => p (S.on_pair ha h).1

theorem plain.fixed (ha : T.ok a) (p : T.plain a) (S : Pick T) :
    S.label a = T.ink a :=
  S.keep (S.unmarked ha p.1.1) (S.unmarked ha.rev p.1.2) (S.unmarked ha.side p.2)

theorem Pick.on_free (S : Pick T) (ha : T.ok a) (p : T.free a) :
    S.label a = if S.onRay (T.side a) then mate (T.base (T.side a)) (T.ink a)
      else T.ink a := by
  simp [label,S.unmarked ha p.1,S.unmarked ha.rev p.2]

theorem free_choice (ha : T.ok a) (p : T.free a) (s : Ink) :
    T.showAt a s ↔ s = T.ink a ∨
      T.Can (T.home (T.side a)) ∧ s = mate (T.base (T.side a)) (T.ink a) := by
  constructor
  · rintro ⟨S,rfl⟩
    rw [S.on_free ha p]
    split
    next u => exact Or.inr ⟨S.can _ ha.side.here.1 u,rfl⟩
    next => exact Or.inl rfl
  · rintro (rfl|⟨u,rfl⟩)
    · exact T.shown a
    · exact ⟨single ha.side u,(single ha.side u).labeled_side ha rfl⟩

theorem free_read {s : Ink} (ha : T.ok a) (p : T.free a) (g : T.showAt a s)
    (S : Pick T) (h : S.onRay (T.side a) ↔ s ≠ T.ink a) : S.label a = s := by
  rw [S.on_free ha p]
  rcases (free_choice ha p s).mp g with rfl|⟨_,rfl⟩
  · rw [ite_eq_right (mt h.mp (fun w => w rfl))]
  · rw [ite_eq_left (h.mpr (mate_diff _ _))]

theorem realize {ι : Type} (a : ι -> Ray) (f : ι -> Ink)
    (h : ∀ i, T.ok (a i)) (p : ∀ i, T.free (a i))
    (s : ∀ i, T.showAt (a i) (f i))
    (k : ∀ i j, T.home (T.side (a i)) = T.home (T.side (a j)) -> i=j) :
    ∃ S : Pick T, ∀ i, S.label (a i) = f i := by
  let ch := fun r => ∃ i, r = T.home (T.side (a i)) ∧ f i ≠ T.ink (a i)
  have can : ∀ r ∈ T.Z, ch r -> T.Can r := by
    rintro _ _ ⟨i,rfl,u⟩
    exact (((free_choice (h i) (p i) _).mp (s i)).resolve_left u).1
  refine ⟨independent T ch can,fun i => free_read (h i) (p i) (s i) _ ?_⟩
  constructor
  · rintro ⟨j,g,u⟩
    exact (k i j g).symm ▸ u
  · exact fun u => ⟨i,rfl,u⟩

theorem disjoint {s : Ink} (ha : T.ok a) (p : T.free a) (t : T.showAt a s)
    (u : T.showAt a.rev s) : False := by
  let g : Bool -> Ray := fun b => if b then a else a.rev
  have h : ∀ b, T.ok (g b) := by rintro (_|_) <;> exact ha
  have k : ∀ b, T.free (g b) := by rintro (_|_);exact p.rev;exact p
  have m : ∀ b, T.showAt (g b) s := by rintro (_|_);exact u;exact t
  have z : ∀ i j, T.home (T.side (g i)) = T.home (T.side (g j)) -> i=j := by
    rintro (_|_) (_|_) e
    · rfl
    · exact absurd e.symm (distinct_corner ha)
    · exact absurd e (distinct_corner ha)
    · rfl
  obtain ⟨S,l⟩ := realize g (fun _ => s) h k m z
  have v := diff_rev (T:=S.recolor) (a:=a) ha
  rw [S.new_ink,S.new_ink] at v
  exact v ((l true).trans (l false).symm)
end

end Net
end Crown.Frame
