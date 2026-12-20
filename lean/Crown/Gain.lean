import Crown.Program
/-! Compare the count of corners at fours before and after a disk
substitution. New interior vertices can all be given fresh names. -/
namespace Crown.Frame
open List Col
open Class12 (D Row Rows Paint par par_perm Integral Exact roll roll_perm
  Motion Rotates Rotations on_set injective_on map_extends nodup_cons_parts
  row_sub allperm par_point par_map par_xor par_agree)
variable {d : Job} {F : Frame d} {u : F.Names} {P Q : Rows} {r s : Row} {n : Int}

variable {R W : List Pip} {I : List Nat} {K : List Stamp} {A B C : Pip}
  {h : Bool} {s₀ : Ink} {G H : Panel}

variable {X Y Z : Rows}

def points (I : List Nat) := 4 * I.count 4

theorem points_cons {n : Nat} :
    points (n::I) = points I + (if n=4 then 4 else 0) := by
  simp only [points,count_cons,beq_iff_eq]
  split <;> omega

theorem outside_rows (P : Rows) : ∃ r : Row, r ∉ P := by
  let r : Row := replicate (P.flatten.length+1) default
  refine ⟨r,fun h => ?_⟩
  obtain ⟨L,t⟩ := pluck h
  have k := t.flatten.length_eq
  rw [flatten_cons,length_append,show r.length=P.flatten.length+1 by simp [r]] at k
  omega

theorem more_rows (P : Rows) (m : Nat) :
    ∃ Q : Rows, m=Q.length ∧ Q.Nodup ∧ ∀ r ∈ Q, r ∉ P := by
  induction m with
  | zero => exact ⟨[],rfl,.nil,by simp⟩
  | succ m ih =>
    obtain ⟨Q,g,k,h⟩ := ih
    obtain ⟨u,p⟩ := outside_rows (P++Q)
    rw [mem_append,not_or] at p
    exact ⟨u::Q,by simp [g],nodup_cons.mpr ⟨p.2,k⟩,forall_mem_cons.mpr ⟨p.1,h⟩⟩

theorem pile_sub {v : Row} : v ∈ pile I Q -> v ∈ Q := by
  induction I generalizing Q with
  | nil => simp [pile]
  | cons n I ih =>
    cases Q with
    | nil => simp [pile]
    | cons u Q =>
      rw [pile_cons,mem_append,mem_cons]
      exact fun k => k.imp (fun h => (mem_replicate.mp h).2) ih

theorem new_points (h : I.length=Q.length) (d : Q.Nodup) (s : ∀ r ∈ Q, r ∉ P) :
    low P 4 + points I ≤ low (pile I Q ++ P) 4 := by
  induction I generalizing Q with
  | nil =>
    have e : Q = [] := length_eq_zero_iff.mp h.symm
    subst Q; simp [points,pile]
  | cons n I ih =>
    obtain _|⟨u,Q⟩ := Q
    · simp at h
    rw [nodup_cons] at d
    rw [forall_mem_cons] at s
    have y := ih (Nat.succ.inj h) d.2 s.2
    have k : u ∉ pile I Q ++ P := by
      rw [mem_append,not_or]
      exact ⟨mt pile_sub d.1,s.1⟩
    have z := low_delta (A:=pile I Q ++ P) (B:=pile (n::I) (u::Q) ++ P)
      (C:=[u]) (by simp) (by
        intro r g
        simp only [mem_singleton] at g
        simp [pile_cons,count_replicate,Ne.symm g]) 4
    rw [points_cons]
    simp only [map_cons,map_nil,sum_cons,sum_nil,Int.add_zero,
      count_eq_zero.mpr k] at z
    have l : (pile (n::I) (u::Q) ++ P).count u=n := by
      rw [pile_cons,append_assoc,count_append,count_replicate_self,count_eq_zero.mpr k,Nat.add_zero]
    rw [l] at z
    unfold credit at z
    split <;> split at z <;> split at z <;> omega

theorem count_cover (nd : Z.Nodup) (m : X ⊆ Z) :
    (Z.map (fun r => (X.count r : Int))).sum = (X.length : Int) := by
  have h := count_tags nd m (fun _ => 1)
  simp only [Int.mul_one] at h
  rw [<-h]; clear h nd m
  induction X <;> simp_all [Int.add_comm]

theorem pay_loss (h : ∀ r, credit 4 (X.count r) ≤ credit 4 (Y.count r) + (Z.count r : Int)) :
    low X 4 ≤ low Y 4 + Z.length := by
  obtain ⟨L,t,k⟩ := cover_extra (S:=[]) (by simp) (X++(Y++Z))
  rw [append_subset,append_subset] at k
  have j := sum_less (p:=[]++L) (fun r _ => h r)
  rw [sum_plus,<-low_tags t k.1,<-low_tags t k.2.1,count_cover t k.2.2] at j
  omega

end Crown.Frame
