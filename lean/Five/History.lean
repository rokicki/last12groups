import Five.Lists

/-! To price a walk, a state needs only the preceding spoke
for a nonzero corner or when a band can follow. After a selected
spoke we retain both it and its predecessor. -/
namespace Crown.Frame.Sight
open List Col
variable {α : Type} {u v : Nat} {c : Col} {s t : Tone}

open Class12 (roll)

variable {P : Fees} {C : Registry} {S : Stock} {b : Bundle} {p : Pin} {G : Graph} {e : Line}

variable {s : Loop} {k : Nat} {x y z : Int} {a d i j : Nat}

abbrev History := Option (Int × Int)
abbrev Departures := Std.HashMap Nat (List Int)

def lastCode : History → Int
  | none => 0
  | some (_,x) => x

def notice (P : Fees) (l : List Int) (x : Int) :=
  l.any (fun y => P.marked y || !(P.joint x y == 0))

def arrive (P : Fees) (r x : Int) (alert : Bool) : History :=
  if P.marked x then some (r,x)
  else if alert then some (0,x) else none

def charge (P : Fees) (h : History) (y : Int) :=
  match h with
  | none => 0
  | some (r,x) => P.joint x y + P.triple r x y

theorem notice_off {l : List Int} (v : y ∈ l) (e : notice P l x ≠ true) :
    P.marked y = false ∧ P.joint x y = 0 := by
  have k : ¬(P.marked y || !(P.joint x y == 0)) = true :=
    fun u => e (any_eq_true.mpr ⟨_,v,u⟩)
  simp at k;exact k

theorem triple_off (e : P.marked x ≠ true) (z y : Int) : P.triple z x y = 0 :=
  ite_eq_right e

theorem charge_eq {l : List Int} (v : y ∈ l) (z : Int) :
    charge P (arrive P z x (notice P l x)) y = P.joint x y + P.triple z x y := by
  rw [arrive]
  split
  · rfl
  next h =>
    rw [triple_off h]
    split
    · rw [charge,triple_off h]
    next t => rw [charge,(notice_off v t).2,Int.add_zero]

theorem next_history {l : List Int} (v : y ∈ l) (z : Int) (f : Bool) :
    arrive P (lastCode (arrive P z x (notice P l x))) y f = arrive P x y f := by
  by_cases u : P.marked y
  · have h : notice P l x := any_eq_true.mpr ⟨_,v,by simp [u]⟩
    simp [arrive,h,u]
    split <;> rfl
  · simp [arrive,u]

def Line.alert (P : Fees) (m : Departures) (e : Line) := notice P (choices m e.dst) e.code
def Line.arrivals (P : Fees) (l r : Departures) (e : Line) : List (Nat × History) :=
  if P.marked e.code then
    (choices l e.src).map fun z => (e.dst,some (z,e.code))
  else [(e.dst,arrive P 0 e.code (e.alert P r))]

def memories (P : Fees) (l r : Departures) (lines : List Line) :=
  gatherUnique Prod.fst Prod.snd (lines.flatMap (Line.arrivals P l r))

theorem memories_mem (h : e ∈ G.lines) (v : z ∈ choices G.before e.src) :
    arrive P z e.code (e.alert P G.after) ∈
      choices (memories P G.before G.after G.lines) e.dst := by
  have m : (e.dst,arrive P z e.code (e.alert P G.after)) ∈
      G.lines.flatMap (Line.arrivals P G.before G.after) := by
    apply over_cases h
    unfold Line.arrivals
    split
    next k =>
      rw [arrive,ite_eq_left k]
      exact mem_map_of_mem v
    next k => simp [arrive,k]
  exact in_unique Prod.fst Prod.snd m

structure Arc where
  src : Nat
  dst : Nat
  pos : Nat
  fee : Int
  glyph : Glyph
  deriving Inhabited, Repr, DecidableEq, Hashable

def station (i : Nat) (h : History) := (hash (i,h)).toNat % 2^60

def lifted (P : Fees) (e : Line) (alert : Bool) (main : Int) (h : History) : Arc :=
  ⟨station e.src h, station e.dst (arrive P (lastCode h) e.code alert),
    e.pos, main + charge P h e.code, e.glyph⟩

def Graph.expand (P : Fees) (G : Graph) :=
  let r := G.after
  let m := memories P G.before r G.lines
  G.lines.flatMap fun e =>
    (choices m e.src).map (lifted P e (e.alert P r) (P.main G.j e.pos e.code))

end Crown.Frame.Sight
