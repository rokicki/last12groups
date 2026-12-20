import Crown.Route
/-! Completeness of the three lists of payments. -/
namespace Crown.Frame
open List Col
open Class12 (D Row Rows Paint par par_perm Integral Exact roll roll_perm
  Motion Rotates Rotations on_set injective_on map_extends nodup_cons_parts
  row_sub allperm par_point par_map par_xor par_agree)
variable {d : Job} {F : Frame d} {u : F.Names} {P Q : Rows} {r s : Row} {n : Int}

namespace One
open Net (hit)


def Pass (a b : Gate) (u v : Guest) := u ∈ a.menu ∧ v ∈ b.menu ∧ a.test b u v

variable {a b c d : Gate} {u f g v : Guest}

theorem Pass.flat (p : Pass a b u v) :
    a.flat b u v ∈ singlesAt a b :=
  over_cases p.1 (mem_map_of_mem (mem_filter.mpr p.2))

theorem Pass.pair (p : Pass a b u f) (q : Pass b c f v) :
    a.direct b c u f v ∈ doublesAt a b c :=
  over_cases p.2.1 (over_cases (mem_filter.mpr ⟨p.1,p.2.2⟩)
    (mem_map_of_mem (mem_filter.mpr q.2)))

theorem Pass.rim (p : Pass a b u f) (q : Pass b c f g) (r : Pass c d g v)
    (x : b.rect f) (y : c.rect g) :
    a.patch b c d u v ∈ triplesAt a b c d :=
  over_cases (mem_filter.mpr ⟨q.1,x⟩) (over_cases (mem_filter.mpr
    ⟨q.2.1,Bool.and_eq_true_iff.mpr ⟨y,q.2.2⟩⟩) (over_cases (mem_filter.mpr ⟨p.1,p.2.2⟩)
    (mem_map_of_mem (mem_filter.mpr r.2))))

theorem pass_plain (p : Pass a b u v) (x : ¬a.s.mark) (y : ¬b.s.mark) :
    a.flat b u v ∈ stages a b c d := by
  rw [stages,ite_eq_right x,ite_eq_right y]
  exact mem_append_left _ p.flat

theorem pass_pair (p : Pass a b u f) (q : Pass b c f v) (x : ¬a.s.mark) (y : b.s.mark) :
    a.direct b c u f v ∈ stages a b c d := by
  rw [stages,ite_eq_right x,ite_eq_left y]
  exact mem_append_left _ (p.pair q)

theorem pass_rim (p : Pass a b u f) (q : Pass b c f g) (r : Pass c d g v)
    (k : a.rim b c d) (x : b.rect f) (y : c.rect g) :
    a.patch b c d u v ∈ stages a b c d := by
  have h : ¬a.s.mark := by
    simp only [Gate.rim,Bool.and_eq_true,Bool.not_eq_true'] at k
    simp [k.1.1.1.1.1]
  rw [stages,ite_eq_right h,ite_eq_left k]
  exact mem_append_right _ (p.rim q r x y)
end One
end Crown.Frame

namespace Crown.Frame
open List Col
open Class12 (D Row Rows Paint par par_perm Integral Exact roll roll_perm
  Motion Rotates Rotations on_set injective_on map_extends nodup_cons_parts
  row_sub allperm par_point par_map par_xor par_agree)
variable {F : Frame .C1} {u : F.Names} {P Q : Rows} {r s : Row} {n : Int}

namespace Net
variable {T : Net F} {i j : D}
variable {a b c : Ray}

noncomputable section
open Classical

open Crown.Frame.One

variable {L : Bans}

def gate (T : Net F) (L : Bans) (a : Ray) := (T.place a).gate (catalog .C1) L
def listAt (T : Net F) (L : Bans) (a : Ray) :=
  stages (T.gate L a) (T.gate L (T.spin a)) (T.gate L (T.spin (T.spin a)))
    (T.gate L (T.spin (T.spin (T.spin a))))

theorem gate_s (ha : T.ok a) (L : Bans) :
    (T.gate L a).s =
      ⟨T.base a,a.2,T.val a==4,T.val a.rev==4,T.val (T.prev a).rev==4,
        T.val (T.spin a).rev==4,T.offer a.rev,T.offer a⟩ := current ha

theorem gate_own (T : Net F) (L : Bans) (a : Ray) : (T.gate L a).own=T.guest a := rfl

theorem gate_mem (ha : T.ok a) (f : T.Avoids L) : T.guest a.rev ∈ (T.gate L a).menu := by
  simp only [gate,Place.gate]
  split
  · refine mem_filter.mpr ⟨place_who ha,?_⟩
    rw [guest_fan,Bool.or_eq_true]
    by_cases e : (T.thin a.rev).isEmpty
    · exact Or.inl e
    right
    rw [thin_eq e,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,Std.HashSet.contains_iff_mem]
    exact f.edge a ha
  · exact place_who ha

theorem gate_pass (ha : T.ok a) (t : T.Best) (f : T.Avoids L) :
    Pass (T.gate L a) (T.gate L (T.spin a)) (T.guest a.rev) (T.guest (T.spin a).rev) := by
  refine ⟨gate_mem ha f,gate_mem ha.spin f,?_⟩
  simp only [Gate.test,gate_own,guest_fan,gate_s ha,gate_s ha.spin,thin_six ha]
  exact local_step ha t

theorem list_at (ha : T.ok a) (L : Bans) :
    T.listAt L a=(T.place a).moves (catalog .C1) L := by
  simp only [listAt,gate,place_spin ha.spin.spin,place_spin ha.spin,place_spin ha];rfl
end


end Net
end Crown.Frame
