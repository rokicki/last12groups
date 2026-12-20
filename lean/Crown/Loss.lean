import Crown.Gain
/-! A deliberately conservative boundary loss. At a marked visit
count four if the number of corners grows, and the decrease otherwise. -/
namespace Crown.Frame
open List Col
open Class12 (D Row Rows Paint par par_perm Integral Exact roll roll_perm
  Motion Rotates Rotations on_set injective_on map_extends nodup_cons_parts
  row_sub allperm par_point par_map par_xor par_agree)
variable {d : Job} {F : Frame d} {u : F.Names} {P Q : Rows} {r s : Row} {n : Int}


def losses : List Slice -> List Nat -> Nat
  | p::R,k::K => (if p.mark then if p.labels.length < k then 4 else p.labels.length-k
                  else 0) + losses R K
  | _,_ => 0
end Crown.Frame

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

open Tile Loop
variable {L M : List Bay} {m n₀ k i₀ j₀ : Nat} {K : List Stamp}

variable {U V : Sketch} {I : List Ray}

variable {J : List Nat}

def oldPoints (T : Net F) (I : List Ray) :=
  I.flatMap fun a => if T.val a = 4 then T.filled a else []

theorem old_length (T : Net F) (I : List Ray) :
    (T.oldPoints I).length = points (I.map T.val) := by
  induction I with
  | nil => rfl
  | cons a I ih =>
    rw [map_cons,points_cons,oldPoints,flatMap_cons,length_append,<-oldPoints,ih]
    split <;> simp_all [filled,Nat.add_comm]

theorem old_covers (s : ∀ a ∈ I, T.ok a) (h : T.heap.count r = 4)
    (k : r ∈ I.flatMap T.filled) : 4 ≤ (T.oldPoints I).count r := by
  obtain ⟨a,u,p⟩ := mem_flatMap.mp k
  obtain ⟨_,e⟩ := mem_replicate.mp p
  subst r
  have l : T.val a = 4 := (heap_count (s a u).here.1).symm.trans h
  obtain ⟨X,Y,rfl⟩ := mem_iff_append.mp u
  simp only [oldPoints,flatMap_append,flatMap_cons,↓reduceIte,count_append,
    filled,count_replicate_self,l];omega

def penalties (T : Net F) : List Bay -> List Nat -> Rows
  | (a,m)::L,k::J =>
    replicate (if T.val a = 4 then if m < k then 4 else m-k else 0)
      (T.home a) ++ T.penalties L J
  | _,_ => []

theorem pen_len (T : Net F) (L : List Bay) (J : List Nat) :
    (T.penalties L J).length=losses (L.map T.look) J := by
  induction L generalizing J with
  | nil => cases J <;> rfl
  | cons w L ih =>
    obtain ⟨a,k⟩ := w
    cases J with
    | nil => rfl
    | cons n J =>
      rw [penalties,length_append,length_replicate,ih,map_cons,losses,look_length]
      simp only [look,beq_iff_eq]

theorem pen_count (h : T.Sound L) (x : L.length = J.length)
    (g : T.heap.count r = 4) : 4 ≤ (T.penalties L J).count r ∨
    ((L.flatMap T.visits).count r ≤ (pile J (T.names L)).count r +
      (T.penalties L J).count r ∧
     (pile J (T.names L)).count r ≤ (L.flatMap T.visits).count r) := by
  induction L generalizing J with
  | nil =>
    obtain rfl := length_eq_zero_iff.mp x.symm
    exact Or.inr ⟨Nat.le_refl _,Nat.le_refl _⟩
  | cons w L ih =>
    obtain ⟨a,m⟩ := w
    obtain _|⟨n,J⟩ := J
    · simp at x
    rw [sound_cons] at h
    have l := ih h.2 (Nat.succ.inj x)
    have y : T.names ((a,m)::L) = T.home a :: T.names L := rfl
    rw [penalties,flatMap_cons,y,pile_cons,count_append,count_append,count_append]
    change 4 ≤ (replicate _ _).count _ + _ ∨
      ((replicate m (T.home a)).count r + _ ≤ _ ∧ _)
    have t : T.visits (a,m) = replicate m (T.home a) := rfl
    simp only [t,count_replicate,beq_iff_eq]
    by_cases k : T.home a=r
    · have ha : T.ok a := h.1.1
      have v : T.val a=4 := (heap_count ha.here.1).symm.trans (by rw [k,g])
      simp only [v,k,↓reduceIte]
      split <;> omega
    · simp only [k,↓reduceIte,Nat.zero_add];exact l
end


end Net
end Crown.Frame
