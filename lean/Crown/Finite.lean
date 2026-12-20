import Crown.Ray
/-! List facts used to count rays in three orders. -/

namespace Crown.Frame
open List

variable {α β : Type} {a b : α} {p q : List α} {P : List (List α)}

theorem sum_eq {p q : List Int} (h : Perm p q) : p.sum = q.sum := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [ih]
  | swap x y l => simp [Int.add_left_comm]
  | trans _ _ g h => exact g.trans h

theorem sum_eq_nat {p q : List Nat} (h : Perm p q) : p.sum = q.sum := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [ih]
  | swap x y l => simp [Nat.add_left_comm]
  | trans _ _ g h => exact g.trans h

theorem sum_less {f g : α -> Int} (h : ∀ i ∈ p, f i ≤ g i) :
    (p.map f).sum ≤ (p.map g).sum := by
  induction p with
  | nil => exact Int.le_refl _
  | cons x p ih =>
    rw [forall_mem_cons] at h
    rw [map_cons,map_cons,sum_cons,sum_cons]
    exact Int.add_le_add h.1 (ih h.2)

theorem sum_sets (P : List (List α)) (f : α -> Int) :
    (P.map (fun r => (r.map f).sum)).sum = (P.flatten.map f).sum := by
  induction P with
  | nil => rfl
  | cons p P ih => simp only [flatten_cons,map_append,map_cons,sum_cons,sum_append,ih]

theorem sum_plus (p : List α) (f g : α -> Int) :
    (p.map (fun i => f i + g i)).sum = (p.map f).sum + (p.map g).sum := by
  induction p with
  | nil => rfl
  | cons i p ih => simp only [map_cons,sum_cons,ih]; omega

theorem sum_minus (p : List α) (f g : α -> Int) :
    (p.map (fun i => f i - g i)).sum = (p.map f).sum - (p.map g).sum := by
  induction p with
  | nil => rfl
  | cons i p ih => simp only [map_cons,sum_cons,ih]; omega

theorem nd_image {f : α -> β} (nd : p.Nodup)
    (h : ∀ i ∈ p, ∀ j ∈ p, f i = f j -> i = j) : (p.map f).Nodup := by
  rw [Nodup,pairwise_map]
  exact Pairwise.imp_of_mem (fun hi hj ne e => ne (h _ hi _ hj e)) nd

theorem nd_one {p : List α} (h : p ∈ P) (nd : P.flatten.Nodup) : p.Nodup := by
  obtain ⟨b,pm⟩ := pluck h
  exact (nodup_append.mp (pm.flatten.nodup_iff.mp nd)).1

theorem only_one (nd : P.flatten.Nodup) (hp : p ∈ P) (hq : q ∈ P)
    (a0 : a ∈ p) (a1 : a ∈ q) : p = q := by
  obtain ⟨b,pm⟩ := pluck hp
  rcases mem_cons.mp (pm.subset hq) with k|k
  · exact k.symm
  · have j := nodup_append.mp (pm.flatten.nodup_iff.mp nd)
    exact False.elim (j.2.2 _ a0 _ (mem_flatten.mpr ⟨q,k,a1⟩) rfl)

theorem flat_assoc (P : List (List α)) (f : α -> List β) :
    (P.map (flatMap f)).flatten = P.flatten.flatMap f := by
  induction P with
  | nil => rfl
  | cons r P ih => simp [ih]

theorem flat_pair (p : List α) (f g : α -> β) :
    (p.flatMap (fun i => [f i,g i])).Perm (p.map f ++ p.map g) := by
  induction p with
  | nil => exact .nil
  | cons i p ih =>
    rw [map_cons,map_cons,flatMap_cons,cons_append,cons_append,cons_append,nil_append]
    exact .cons _ ((Perm.cons _ ih).trans perm_middle.symm)

end Crown.Frame
