import Five.Lists

/-! At a high vertex only collect corners touching a ticket from
a negative angle price. A bad triangle must have such a price. -/
namespace Crown.Frame.Sight
open List Col
variable {α : Type} {u v : Nat} {c : Col} {s t : Tone}

open Class12 (roll)

variable {P : Fees} {C : Registry} {S : Stock} {b : Bundle} {p : Pin} {G : Graph} {e : Line}

variable {s : Loop} {k : Nat} {x y z : Int} {a d i j : Nat}

def Fees.watch (P : Fees) : Std.HashSet Nat :=
  harvest P.angle.toList fun (r,v) => if v < 0 then [r.1,r.2] else []

def touches (W : Std.HashSet Nat) (r : Pin) := W.contains r.1 || W.contains r.2

theorem watched (e : P.bend p < 0) : p.1 ∈ P.watch ∧ p.2 ∈ P.watch := by
  have i := getD_nonzero (m:=P.angle) (Int.ne_of_lt e)
  constructor <;> exact in_harvest (.inr ⟨_,i,by simp [show P.angle.getD p 0 < 0 from e]⟩)

theorem touches_knot (W : Std.HashSet Nat) (x y : Int) :
    touches W (knot x y) ↔ x.natAbs ∈ W ∨ y.natAbs ∈ W := by
  unfold knot;split <;> simp [touches,Std.HashSet.contains_iff_mem,or_comm]

def Graph.angles (W : Std.HashSet Nat) (G : Graph) :=
  let m := G.before
  let small := m.map fun _ l => l.filter fun x => W.contains x.natAbs
  G.lines.flatMap fun e =>
    (choices (if W.contains e.code.natAbs then m else small) e.src).map fun x => knot x e.code

theorem high_angle {W : Std.HashSet Nat} (c : s.Closed) (f : s.Follows G) (h : k<s.n)
    (u : touches W (knot (s.left k).code (s.word k))) :
    knot (s.left k).code (s.word k) ∈ G.angles W := by
  have i := Loop.entry c f h
  apply over_cases (f.2 k h)
  refine mem_map.mpr ⟨(s.left k).code,?_,rfl⟩
  split
  · exact i
  next z =>
    have y := ((touches_knot _ _ _).mp u).resolve_right (mt Std.HashSet.contains_iff_mem.mpr z)
    rw [choices,Std.HashMap.getD_map]
    rw [choices,Std.HashMap.getD_eq_getD_getElem?] at i
    cases e : G.before[(s.edge k).src]? <;>
      simp [e,Std.HashSet.contains_iff_mem,y] at i ⊢
    exact i

def corners (P : Fees) (S : Stock) :=
  let w := P.watch
  let r := harvest S.low fun b => (pegs b.ss).map b.angle
  harvest S.high (Graph.angles w) r

theorem corners_low (a : b ∈ S.low) (v : p ∈ pegs b.ss) : b.angle p ∈ corners P S :=
  in_harvest (.inl (in_harvest (.inr ⟨_,a,mem_map_of_mem v⟩)))

theorem corners_high (a : G ∈ S.high) (c : s.Closed) (f : s.Follows G) (h : k<s.n)
    (u : touches P.watch (knot (s.left k).code (s.word k))) :
    knot (s.left k).code (s.word k) ∈ corners P S :=
  in_harvest (.inr ⟨_,a,high_angle c f h u⟩)

abbrev Slot := Int × Pin

def slotEntry (x y z : Int) : Slot := (y,pairKey x.natAbs z.natAbs)

def Graph.bandSlots (P : Fees) (G : Graph) :=
  let l := G.before
  let r := G.after
  G.lines.flatMap fun e =>
    if P.marked e.code then
      (choices l e.src).flatMap fun x =>
        (choices r e.dst).map fun z => slotEntry x e.code z
    else []

def bandSlots (P : Fees) (S : Stock) :=
  let l := harvest S.low fun b =>
    ((pegs b.ss).filter (fun p => P.marked (b.w p))).map fun p =>
      slotEntry (b.leftCode p) (b.w p) (b.rightCode p)
  harvest S.high (Graph.bandSlots P) l

theorem slots_low (a : b ∈ S.low) (v : p ∈ pegs b.ss) (m : P.marked (b.w p)) :
    slotEntry (b.leftCode p) (b.w p) (b.rightCode p) ∈ bandSlots P S :=
  in_harvest (.inl (in_harvest (.inr ⟨_,a,mem_map_of_mem (mem_filter.mpr ⟨v,m⟩)⟩)))

theorem slots_high (a : G ∈ S.high) (c : s.Closed) (f : s.Follows G) (h : k<s.n)
    (m : P.marked (s.word k)) :
    slotEntry (s.left k).code (s.word k) (s.right k).code ∈ bandSlots P S := by
  apply in_harvest
  refine .inr ⟨G,a,?_⟩
  apply over_cases (f.2 k h)
  change P.marked (s.edge k).code = true at m
  simp only [m,↓reduceIte]
  exact over_cases (Loop.entry c f h) (mem_map_of_mem (Loop.exit c f h))

end Crown.Frame.Sight
