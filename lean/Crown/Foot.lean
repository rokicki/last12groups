import Crown.Arrange

/-! Comparing all corners is equivalent to comparing the incoming ones. -/
namespace Crown.Frame
open List Col
open Class12 (D Row Rows Paint par par_perm Integral Exact roll roll_perm
  Motion Rotates Rotations on_set injective_on map_extends nodup_cons_parts
  row_sub allperm par_point par_map par_xor par_agree)
variable {d : Job} {F : Frame d} {u : F.Names} {P Q : Rows} {r s : Row} {n : Int}

open Loop

theorem scaled (A : Rows) (n : Nat) : low (A++A) (2*n) = 2*low A n := by
  have h : fits (A++A) (2*n) = fits A n := by
    funext r
    simp only [fits,count_append]
    have w : A.count r + A.count r ≤ 2*n ↔ A.count r ≤ n := by omega
    simp [w]
  unfold low
  rw [h,countP_append]
  omega

def Ahead (A B : Rows) :=
  low A 4 < low B 4 ∨ (low A 4 = low B 4 ∧
    (low A 6 < low B 6 ∨ (low A 6 = low B 6 ∧ low A 8 < low B 8)))

theorem ahead_twice {A B : Rows} (h : Ahead (A++A) (B++B)) : Better A B := by
  have : low (A++A) 4 = 2*low A 2 := scaled A 2
  have : low (A++A) 6 = 2*low A 3 := scaled A 3
  have : low (A++A) 8 = 2*low A 4 := scaled A 4
  have : low (B++B) 4 = 2*low B 2 := scaled B 2
  have : low (B++B) 6 = 2*low B 3 := scaled B 3
  have : low (B++B) 8 = 2*low B 4 := scaled B 4
  unfold Ahead at h
  unfold Better
  omega

theorem ahead_perm {A B : Rows} (h : A.Perm P) (k : B.Perm Q) :
    Ahead A B ↔ Ahead P Q := by
  simp only [Ahead,low_perm h,low_perm k]

namespace Tile
variable {A B : List Tile} {S : Site F}

def foot (S : Site F) (A : List Tile) := (loops A).flatten.map S.tag

theorem foot_perm (S : Site F) (h : A.Perm B) : (foot S A).Perm (foot S B) :=
  (h.map loop).flatten.map _

@[simp] theorem foot_app (S : Site F) (A B : List Tile) :
    foot S (A++B) = foot S A ++ foot S B := by
  rw [foot,loops_append,flatten_append,map_append]; rfl

@[simp] theorem foot_cons (S : Site F) (t : Tile) (A : List Tile) :
    foot S (t::A) = t.loop.map S.tag ++ foot S A := by
  rw [foot,loops_cons,flatten_cons,map_append]; rfl

end Tile

namespace Net
noncomputable section
variable {T : Net F}
def heap (T : Net F) := T.rays.map T.home

theorem heap_bag (T : Net F) : T.heap.Perm (T.bag++T.bag) := by
  have p := tag_perm T.site (complete_net T) (fun _ e => (T.m.pos _ e).len)
    (fun _ e => (T.m.neg _ e).len)
  have l : ∀ L ∈ faces T.P T.Q, Closed T.site.tag L := by
    intro L m
    rcases mem_append.mp m with k|k
    · obtain ⟨r,h,rfl⟩ := mem_map.mp k
      exact (order_closed _ true (T.m.pos _ h).len).mpr (T.tags _ (mem_append_left _ h))
    · obtain ⟨r,h,rfl⟩ := mem_map.mp k
      exact (order_closed _ false (T.m.neg _ h).len).mpr (T.tags _ (mem_append_right _ h))
  exact ((faces_net T).symm.map T.home).trans (p l)

theorem vcount (h : r ∈ T.Z) : T.bag.count r = r.length := by
  obtain ⟨z,v⟩ := pluck h
  have nd := v.flatten.nodup_iff.mp (T.rot.vertices.nodup_iff.mpr T.m.distinct)
  have h0 : (r.map T.toRow).count r = r.length := by
    rw [map_inj_left.mpr (show ∀ i ∈ r, T.toRow i = r from fun i m => to_eq h m),
      map_const',count_replicate_self]
  have d : r ∉ z.flatten.map T.toRow := by
    intro e
    obtain ⟨i,m,rfl⟩ := mem_map.mp e
    have e := T.rot.vertices.subset (v.flatten.symm.subset (by
      rw [flatten_cons];exact mem_append_right _ m))
    exact (nodup_cons_parts nd).2.2 i (arrives e) m
  rw [bag,((T.rot.vertices.symm.trans v.flatten).map T.toRow).count_eq,flatten_cons,
    map_append,count_append,h0,count_eq_zero.mpr d,Nat.add_zero]

theorem heap_count (h : r ∈ T.Z) : T.heap.count r = deg r := by
  rw [T.heap_bag.count_eq,count_append,vcount h,deg]
  omega
end

end Net
end Crown.Frame
