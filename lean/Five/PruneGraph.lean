import Five.Trip

/-! Remove unsupported external tickets. Two steps of local trimming
on the medium graphs suffice in each round. -/
namespace Crown.Frame.Sight
open List Col
variable {α : Type} {u v : Nat} {c : Col} {s t : Tone}

open Class12 (roll)


def trim (l : List Line) :=
  let left := Std.HashSet.ofList (l.map Line.dst)
  let right := Std.HashSet.ofList (l.map Line.src)
  l.filter fun e => left.contains e.src && right.contains e.dst

abbrev Signs := Std.HashSet Int

def Graph.select (g : Graph) (s : Signs) :=
  let lines := g.lines.filter (fun e => s.contains (-e.code))
  Graph.mk g.j (if g.j=0 then lines else trim (trim lines))

structure Stock where
  low : List Bundle
  high : List Graph

def initial (C : Registry) : Stock := ⟨C.cases,graphs C⟩

def Stock.seen (p : Stock) : Signs :=
  let s := p.low.foldl (fun m b => (boundary b.ss).foldl Std.HashSet.insert m) (∅ : Signs)
  p.high.foldl (fun m g => g.lines.foldl (fun s e => s.insert e.code) m) s

def Stock.next (p : Stock) :=
  let s := p.seen
  Stock.mk (p.low.filter (fun b => (boundary b.ss).all (fun w => s.contains (-w))))
    (p.high.map (fun g => g.select s))

def retained (C : Registry) := (initial C).next.next.next

variable {r : Loop} {k : Nat} {g : Graph} {p : Stock} {b : Bundle} {e : Line} {S : Signs}

theorem trim_keeps (q : r.Closed) {l : List Line} (h : ∀ i<r.n, r.edge i ∈ l)
    (v : k<r.n) : r.edge k ∈ trim l := by
  have u := prevN_lt v
  have m := q _ u
  rw [nextN_prev v] at m
  simp only [trim,mem_filter,Std.HashSet.contains_iff_mem,Std.HashSet.mem_ofList,
    Bool.and_eq_true,contains_iff_mem]
  exact ⟨h _ v,mem_map.mpr ⟨_,h _ u,m⟩,mem_map.mpr ⟨_,h _ (nextN_lt v),(q k v).symm⟩⟩

theorem seen_fold {α : Type} {l : List α} {m : Signs} {i : Int} {f : Signs → α → Signs}
    (h : ∀ s a, i ∈ s → i ∈ f s a) (u : i ∈ m ∨ ∃ a ∈ l, ∀ s, i ∈ f s a) :
    i ∈ l.foldl f m := by
  induction l generalizing m with
  | nil => simpa using u
  | cons a l ih =>
    rw [foldl_cons]
    apply ih
    rcases u with v|⟨b,k,q⟩
    · exact Or.inl (h _ _ v)
    · rcases mem_cons.mp k with rfl|e
      · exact Or.inl (q _)
      · exact Or.inr ⟨_,e,q⟩

theorem seen_direct {α : Type} {l : List α} {m : Signs} {i : Int} {f : α → Int}
    (u : i ∈ m ∨ ∃ a ∈ l, f a=i) : i ∈ l.foldl (fun s a => s.insert (f a)) m := by
  apply seen_fold
  · intro s a v;simp [v]
  rcases u with u|⟨a,h,rfl⟩
  · exact Or.inl u
  · exact Or.inr ⟨a,h,fun s => by simp⟩

theorem seen_low (h : b ∈ p.low) {w : Int} (u : w ∈ boundary b.ss) :
    p.seen.contains w := by
  rw [Std.HashSet.contains_iff_mem,Stock.seen]
  refine seen_fold (fun _ _ z => seen_direct (Or.inl z)) (Or.inl ?_)
  exact seen_fold (fun _ _ z => seen_direct (f:=id) (Or.inl z))
    (Or.inr ⟨b,h,fun _ => seen_direct (f:=id) (Or.inr ⟨_,u,rfl⟩)⟩)

theorem seen_high (h : g ∈ p.high) (u : e ∈ g.lines) :
    p.seen.contains e.code := by
  rw [Std.HashSet.contains_iff_mem,Stock.seen]
  exact seen_fold (fun _ _ z => seen_direct (Or.inl z))
    (Or.inr ⟨g,h,fun _ => seen_direct (Or.inr ⟨_,u,rfl⟩)⟩)

end Crown.Frame.Sight
