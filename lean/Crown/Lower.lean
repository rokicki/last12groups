import Crown.Buckets
/-! Least labels in a finite search. We only need an underestimate
for each reachable key. The search may include additional states. -/
namespace Crown.Frame
open List

abbrev Bounds (α : Type) [BEq α] [Hashable α] := Std.HashMap α Int
variable {α β γ : Type} [BEq α] [Hashable α] {k : α} {x y : Int}
  {m : Bounds α} {s : List β} {b : β}

def Covers (m : Bounds α) (k : α) (x : Int) :=
  ∃ y, m[k]?=some y ∧ y ≤ x

def improve (m : Bounds α) (k : α) (x : Int) :=
  match m[k]? with
  | none => m.insert k x
  | some y => if x<y then m.insert k x else m

def floorTest (m : Bounds α) (k : α) (b : Int) :=
  match m[k]? with
  | none => true
  | some x => decide (b ≤ x)

theorem Covers.mono (p : Covers m k x) (h : x ≤ y) : Covers m k y := by
  obtain ⟨v,r,s⟩ := p
  exact ⟨v,r,Int.le_trans s h⟩

theorem Covers.bound (p : Covers m k x) (t : floorTest m k y) : y ≤ x := by
  obtain ⟨v,r,s⟩ := p
  rw [floorTest,r] at t
  exact Int.le_trans (of_decide_eq_true t) s

theorem fold_cover {f : Bounds α -> β -> Bounds α}
    (h : ∀ n u, Covers n k x -> Covers (f n u) k x)
    (q : Covers m k x ∨ ∃ u ∈ s, ∀ n, Covers (f n u) k x) :
    Covers (s.foldl f m) k x := by
  induction s generalizing m with
  | nil => exact q.resolve_right (by simp)
  | cons a s ih =>
    apply ih
    rcases q with q|⟨u,i,r⟩
    · exact Or.inl (h _ _ q)
    rcases mem_cons.mp i with e|e
    · subst u; exact Or.inl (r _)
    exact Or.inr ⟨u,e,r⟩

variable [LawfulBEq α]

theorem improve_self (m : Bounds α) (k : α) (x : Int) : Covers (improve m k x) k x := by
  unfold improve
  split
  · exact ⟨x,by simp,Int.le_refl x⟩
  next y h =>
    split
    · exact ⟨x,by simp,Int.le_refl x⟩
    next => exact ⟨y,h,by omega⟩

theorem Covers.stay (p : Covers m k x) (a : α) (b : Int) :
    Covers (improve m a b) k x := by
  obtain ⟨v,r,s⟩ := p
  by_cases e : a=k
  · subst a
    rw [improve,r];simp only
    split
    next => exact ⟨b,by simp,by omega⟩
    · exact ⟨v,r,s⟩
  unfold improve
  split
  · exact ⟨v,by simp [Std.HashMap.getElem?_insert,e,r],s⟩
  · split
    · exact ⟨v,by simp [Std.HashMap.getElem?_insert,e,r],s⟩
    · exact ⟨v,r,s⟩

theorem Covers.listing (h : Covers m k x) :
    ∃ y, (k,y) ∈ m.toList ∧ y ≤ x := by
  simpa only [Covers,Std.HashMap.mem_toList_iff_getElem?_eq_some] using h

def collect (s : List β) (f : β -> α) (g : β -> Int) :=
  s.foldl (fun m b => improve m (f b) (g b)) (∅ : Bounds α)

theorem collect_mem (h : b ∈ s) (f : β -> α) (g : β -> Int) :
    Covers (collect s f g) (f b) (g b) := by
  exact fold_cover (fun _ _ p => p.stay _ _) (Or.inr ⟨b,h,fun n => improve_self n _ _⟩)

abbrev Matrix (α : Type) (β : Type) [BEq α] [Hashable α] :=
  Std.HashMap α (List (β × Int))
def advanceCosts [BEq β] [Hashable β] (g : Matrix α β) (m : Bounds α) :=
  m.toList.foldl (fun n p => (choices g p.1).foldl
    (fun r q => improve r q.1 (p.2+q.2)) n) (∅ : Bounds β)

theorem advance_bound [BEq β] [Hashable β] [LawfulBEq β] {g : Matrix α β}
    (h : Covers m k x) (r : (b,y) ∈ choices g k) :
    Covers (advanceCosts g m) b (x+y) := by
  obtain ⟨v,q,s⟩ := h.listing
  refine fold_cover (fun _ _ p => fold_cover (fun _ _ u => u.stay _ _) (Or.inl p))
    (Or.inr ⟨_,q,fun n => ?_⟩)
  exact fold_cover (fun _ _ u => u.stay _ _)
    (Or.inr ⟨_,r,fun a => (improve_self a _ _).mono (Int.add_le_add_right s y)⟩)

end Crown.Frame
