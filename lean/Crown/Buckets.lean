import Crown.Previous
/-! Finite tables used to index the enumerations. -/
namespace Crown.Frame
open List

variable {α β γ : Type} {L : List α}

def gather [BEq β] [Hashable β]
    (key : α -> β) (value : α -> γ) (L : List α) : Std.HashMap β (List γ) :=
  L.foldl (fun m u => m.insert (key u) (value u :: m.getD (key u) [])) ∅

def choices [BEq β] [Hashable β] (m : Std.HashMap β (List γ)) (k : β) : List γ :=
  m.getD k []

theorem gather_mem [BEq β] [Hashable β] [LawfulBEq β] {u : α}
    (key : α -> β) (value : α -> γ) (h : u ∈ L) :
    value u ∈ choices (gather key value L) (key u) := by
  let f (m : Std.HashMap β (List γ)) (x : α) :=
    m.insert (key x) (value x :: m.getD (key x) [])
  have aux (l : List α) (m : Std.HashMap β (List γ))
      (e : u ∈ l ∨ value u ∈ m.getD (key u) []) :
      value u ∈ (l.foldl f m).getD (key u) [] := by
    induction l generalizing m with
    | nil => exact e.resolve_left (not_mem_nil)
    | cons a l ih =>
      apply ih
      simp only [f,Std.HashMap.getD_insert]
      rcases e with h|h
      · rcases mem_cons.mp h with rfl|h
        · simp
        · exact Or.inl h
      · right;split
        next k => rw [eq_of_beq k];exact mem_cons_of_mem _ h
        · exact h
  exact aux L ∅ (Or.inl h)

def distinct [BEq α] [Hashable α] (L : List α) := (Std.HashSet.ofList L).toList

@[simp] theorem mem_distinct [BEq α] [Hashable α] [LawfulBEq α] {u : α} :
    u ∈ distinct L ↔ u ∈ L := by
  rw [distinct,Std.HashSet.mem_toList,Std.HashSet.mem_ofList,contains_iff_mem]

def indexBy [BEq β] [Hashable β] (key : α -> β) (L : List α) := gather key id L

theorem index_mem [BEq β] [Hashable β] [LawfulBEq β] {u : α}
    (key : α -> β) (h : u ∈ L) : u ∈ choices (indexBy key L) (key u) :=
  gather_mem key id h

theorem test_flat {p : α -> Bool} {q : β -> α} {L : List β} :
    (L.map q).all p ↔ ∀ u ∈ L, p (q u) := by simp [all_eq_true]

theorem pass_case {p : α -> Bool} {x : α} (t : L.all p) (m : x ∈ L) : p x :=
  all_eq_true.mp t _ m

theorem over_cases {f : β -> List α} {L : List β}
    {a : α} {b : β} (h : b ∈ L) (k : a ∈ f b) :
    a ∈ L.flatMap f := mem_flatMap.mpr ⟨b,h,k⟩

end Crown.Frame
