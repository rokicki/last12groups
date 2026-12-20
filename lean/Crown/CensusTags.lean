import Crown.Best
/-! Local comparison of degree counts by a list of distinct tags. -/
namespace Crown.Frame
open List Col
open Class12 (D Row Rows Paint par par_perm Integral Exact roll roll_perm
  Motion Rotates Rotations on_set injective_on map_extends nodup_cons_parts
  row_sub allperm par_point par_map par_xor par_agree)
variable {d : Job} {F : Frame d} {u : F.Names} {P Q : Rows} {r s : Row} {n : Int}

variable {A B C : Rows}

theorem cover_extra {α : Type} [DecidableEq α] {S : List α} (nd : S.Nodup) (L : List α) :
    ∃ R, (S ++ R).Nodup ∧ L ⊆ S ++ R := by
  induction L with
  | nil => exact ⟨[],by simpa,by simp⟩
  | cons a L ih =>
    obtain ⟨R,h,s⟩ := ih
    by_cases m : a ∈ S ++ R
    · exact ⟨R,h,cons_subset.mpr ⟨m,s⟩⟩
    · have t := perm_middle (a:=a) (l₁:=S) (l₂:=R)
      exact ⟨a::R,t.nodup_iff.mpr (nodup_cons.mpr ⟨m,h⟩),
        cons_subset.mpr ⟨t.symm.subset mem_cons_self,fun _ k => t.symm.subset (mem_cons_of_mem _ (s k))⟩⟩

theorem zero_sum {α : Type} {L : List α} {f : α -> Int}
    (h : ∀ i ∈ L, f i = 0) : (L.map f).sum = 0 := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [forall_mem_cons] at h
    rw [map_cons,sum_cons,h.1,ih h.2,Int.add_zero]

theorem single_sum {α : Type} [DecidableEq α] {L : List α} (h : L.Nodup)
    {a : α} (m : a ∈ L) (b : Int) :
    (L.map (fun i => if i=a then b else 0)).sum = b := by
  obtain ⟨l,t⟩ := pluck m
  have w := (nodup_cons.mp (t.nodup_iff.mp h)).1
  rw [sum_eq (t.map _),map_cons,sum_cons,ite_eq_left rfl,zero_sum,Int.add_zero]
  exact fun i e => ite_eq_right (fun g : i = a => w (g ▸ e))

theorem count_tags {α : Type} [BEq α] [LawfulBEq α] [DecidableEq α] {S L : List α}
    (nd : S.Nodup) (m : L ⊆ S) (f : α -> Int) :
    (L.map f).sum = (S.map (fun i => (L.count i : Int) * f i)).sum := by
  induction L with
  | nil => rw [map_nil,sum_nil];exact (zero_sum (by simp)).symm
  | cons a L ih =>
    obtain ⟨a0,m0⟩ := cons_subset.mp m
    rw [map_cons,sum_cons,ih m0,<-single_sum nd a0 (f a),<-sum_plus]
    apply congrArg sum
    apply map_inj_left.mpr
    intro i _
    by_cases e : i=a
    · subst i
      simp [Int.add_mul,Int.add_comm]
    · simp [e,Ne.symm e]

def credit (k n : Nat) : Int := if n ≤ k then n else 0

theorem low_tags (nd : C.Nodup) (m : A ⊆ C) (k : Nat) :
    (low A k : Int) = (C.map (fun r => credit k (A.count r))).sum := by
  have f (L : Rows) : (L.countP (fits A k) : Int) =
      (L.map (fun r => if A.count r ≤ k then (1:Int) else 0)).sum := by
    induction L with
    | nil => rfl
    | cons r L ih =>
      rw [countP_cons,map_cons,sum_cons,fits]
      split <;> simp_all
      all_goals omega
  unfold low
  rw [f,count_tags nd m]
  apply congrArg sum
  apply map_inj_left.mpr
  intro r _
  unfold credit
  split <;> simp

theorem low_delta (nd : C.Nodup) (g : ∀ r, r ∉ C -> A.count r = B.count r) (k : Nat) :
    (low B k : Int) - low A k =
      (C.map (fun r => credit k (B.count r) - credit k (A.count r))).sum := by
  obtain ⟨R,t,h⟩ := cover_extra nd (A++B)
  have m : A ⊆ C++R := fun _ p => h (mem_append_left _ p)
  have n : B ⊆ C++R := fun _ p => h (mem_append_right _ p)
  rw [low_tags t n,low_tags t m,<-sum_minus,map_append,sum_append,zero_sum (L:=R),Int.add_zero]
  intro r e
  rw [g r (fun u => (nodup_append.mp t).2.2 r u r e rfl),Int.sub_self]

end Crown.Frame
