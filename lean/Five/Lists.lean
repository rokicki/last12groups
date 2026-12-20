import Five.LocalCost

/-! Some small operations for merging the lists from many graphs.
Each list may be freed as soon as it has been scanned. -/
namespace Crown.Frame.Sight
open List Col
variable {α : Type} {u v : Nat} {c : Col} {s t : Tone}

open Class12 (roll)

variable {P : Fees} {C : Registry} {S : Stock} {b : Bundle} {p : Pin} {G : Graph} {e : Line}

variable {s : Loop} {k : Nat} {x y z : Int} {a d i j : Nat}

variable {β γ : Type}

def harvest [BEq β] [Hashable β] (l : List α) (f : α → List β)
    (m : Std.HashSet β := ∅) :=
  l.foldl (fun w a => (f a).foldl Std.HashSet.insert w) m

section
variable [BEq β] [Hashable β] [LawfulBEq β]

theorem in_inserts {l : List β} {m : Std.HashSet β} {x : β}
    (h : x ∈ m ∨ x ∈ l) : x ∈ l.foldl Std.HashSet.insert m := by
  induction l generalizing m with
  | nil => exact h.resolve_right not_mem_nil
  | cons b l ih =>
    rw [foldl_cons]
    apply ih
    simp only [Std.HashSet.mem_insert,beq_iff_eq]
    rw [mem_cons] at h
    grind

theorem in_harvest {l : List α} {f : α → List β} {m : Std.HashSet β} {x : β}
    (h : x ∈ m ∨ ∃ a ∈ l, x ∈ f a) : x ∈ harvest l f m := by
  induction l generalizing m with
  | nil => exact h.resolve_right (by simp)
  | cons b l ih =>
    apply ih
    rcases h with u|⟨a,v,w⟩
    · exact .inl (in_inserts (.inl u))
    rcases mem_cons.mp v with rfl|i
    · exact .inl (in_inserts (.inr w))
    · exact .inr ⟨_,i,w⟩

def gatherUnique [BEq γ] [Hashable γ] (key : α → β) (value : α → γ) (l : List α) :=
  (gather key value l).map fun _ => distinct

theorem in_unique [BEq γ] [Hashable γ] [LawfulBEq γ] {l : List α} {a : α}
    (key : α → β) (value : α → γ) (h : a ∈ l) :
    value a ∈ choices (gatherUnique key value l) (key a) := by
  have u := gather_mem key value h
  simp only [gatherUnique,choices,Std.HashMap.getD_map]
  rw [choices,Std.HashMap.getD_eq_getD_getElem?] at u
  cases e : (gather key value l)[key a]? <;> simp [e] at u ⊢
  exact u

theorem getD_nonzero {m : Std.HashMap β Int} {k : β} (e : m.getD k 0 ≠ 0) :
    (k,m.getD k 0) ∈ m.toList := by
  rw [Std.HashMap.mem_toList_iff_getElem?_eq_some,Std.HashMap.getD_eq_getD_getElem?]
  rw [Std.HashMap.getD_eq_getD_getElem?] at e
  cases h : m[k]? <;> simp [h] at e ⊢
end

def Graph.before (G : Graph) := gatherUnique Line.dst Line.code G.lines
def Graph.after (G : Graph) := gatherUnique Line.src Line.code G.lines

namespace Loop
def left (s : Loop) (k : Nat) := s.edge (prevN s.n k)
def right (s : Loop) (k : Nat) := s.edge (nextN s.n k)
def word (s : Loop) (k : Nat) := (s.edge k).code

theorem to_left (c : s.Closed) (h : k<s.n) : (s.left k).dst = (s.edge k).src := by
  have u := c _ (prevN_lt h)
  rw [nextN_prev h] at u;exact u

theorem entry (c : s.Closed) (f : s.Follows G) (h : k<s.n) :
    (s.left k).code ∈ choices G.before (s.edge k).src := by
  rw [← to_left c h]
  exact in_unique _ _ (f.2 _ (prevN_lt h))

theorem exit (c : s.Closed) (f : s.Follows G) (h : k<s.n) :
    (s.right k).code ∈ choices G.after (s.edge k).dst := by
  rw [c _ h]
  exact in_unique _ _ (f.2 _ (nextN_lt h))
end Loop
end Crown.Frame.Sight
