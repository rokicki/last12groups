import Five.Overlay
import Five.Atlas
/-! Search a bounded portion of the product of the observed graph
and a model. Only the first successful visit to a model face is kept. -/
namespace Crown.Frame.Sight
open List Col
variable {α : Type} {u v : Nat} {c : Col} {s t : Tone}

variable {W : World α} {a : α} {k m : Cell} {L : List Fact}

structure Spot where
  atNode : Nat
  num : Nat
  deriving Repr, Inhabited

variable {B : Board} {M : Atlas} {r p q : Spot} {G : List Spot} {A : List Nat}

def Spot.ink (M : Atlas) (p : Spot) := (item M p.num).val

def Spot.fits (B : Board) (M : Atlas) (p : Spot) : Bool :=
  p.num < M.size && match (Board.get B p.atNode).tone with
    | some t => t.first == p.ink M && t.last == p.ink M
    | none => false

def Spot.next (B : Board) (M : Atlas) (p : Spot) (c : Col) : Option Spot :=
  ((Board.get B p.atNode).exit c).map (fun n => ⟨n,hop M p.num c⟩)

def Spot.kids (B : Board) (M : Atlas) (p : Spot) :=
  colors.filterMap (p.next B M)

def Spot.child (B : Board) (M : Atlas) (q p : Spot) :=
  p.fits B M ∧ q ∈ p.kids B M

def explore (B : Board) (M : Atlas) (A : List Nat) (G : List Spot) : Nat → List Spot
  | 0 => []
  | k+1 =>
    match G with
    | [] => []
    | p::G =>
      if !A.contains p.num && p.fits B M then
        p :: explore B M (p.num::A) (p.kids B M ++ G) k
      else explore B M A G k

def reached (B : Board) (M : Atlas) (r : Spot) :=
  explore B M [r.num] (r.kids B M) 135

def passes (B : Board) (M : Atlas) (r : Spot) : Bool :=
  r.fits B M && decide (Duo.big ((r::reached B M r).map (Spot.ink M)))

def Sprout (B : Board) (M : Atlas) (K : Spot → Prop) : List Spot → Prop
  | [] => True
  | p::G => K p ∧ Sprout B M (fun q => K q ∨ q.child B M p) G

structure Visits (B : Board) (M : Atlas) (A : List Nat) (K : Spot → Prop) (G : List Spot) : Prop where
  fits : ∀ q ∈ G, q.fits B M
  unique : ((G.map Spot.num) ++ A).Nodup
  tree : Sprout B M K G

theorem visited {K : Spot → Prop} (h : ∀ q ∈ G, K q) (e : A.Nodup) (n : Nat) :
    Visits B M A K (explore B M A G n) := by
  induction n generalizing A K G with
  | zero => exact ⟨by simp [explore],e,trivial⟩
  | succ n ih =>
    cases G with
    | nil => exact ⟨by simp [explore],e,trivial⟩
    | cons p G =>
      rw [explore]
      rw [forall_mem_cons] at h
      split
      next v =>
        simp only [Bool.and_eq_true,Bool.not_eq_true'] at v
        have all : ∀ q ∈ p.kids B M ++ G, K q ∨ q.child B M p :=
          forall_mem_append.mpr ⟨fun q k => Or.inr ⟨v.2,k⟩,fun q k => Or.inl (h.2 q k)⟩
        have ne : p.num ∉ A := fun h => by have w := contains_iff_mem.mpr h;rw [v.1] at w; contradiction
        have a := ih all (nodup_cons.mpr ⟨ne,e⟩)
        refine ⟨forall_mem_cons.mpr ⟨v.2,a.fits⟩,?_,h.1,a.tree⟩
        rw [map_cons,cons_append]
        exact perm_middle.nodup_iff.mp a.unique
      · exact ih h.2 e

theorem reaches (h : r.fits B M) :
    (∀ p ∈ r::reached B M r, p.fits B M) ∧
    ((r::reached B M r).map Spot.num).Nodup ∧
    Sprout B M (fun q => q.child B M r) (reached B M r) := by
  have t := visited (B:=B) (M:=M) (G:=r.kids B M) (K:=fun q => q.child B M r)
    (fun q k => ⟨h,k⟩) (show [r.num].Nodup by simp) 135
  exact ⟨forall_mem_cons.mpr ⟨h,t.fits⟩,(perm_append_comm.nodup_iff.mp t.unique),t.tree⟩

theorem Sprout.span {u v : five.Names} {f : Spot → Branch} {K : Spot → Prop} {J : Branch → Prop}
    (t : Sprout B M K G)
    (first : ∀ p ∈ G, K p → J (f p))
    (step : ∀ p ∈ G, ∀ q ∈ G, p.child B M q → Branch.follows u v (f p) (f q)) :
    Branch.span u v J (G.map f) := by
  induction G generalizing K J with
  | nil => trivial
  | cons p G ih =>
    rw [Sprout] at t
    rw [map_cons,Branch.span]
    refine ⟨first p mem_cons_self t.1,ih t.2 ?_
      (fun _ ha _ hb => step _ (mem_cons_of_mem _ ha) _ (mem_cons_of_mem _ hb))⟩
    intro q hq
    exact Or.imp (first q (mem_cons_of_mem _ hq))
      (step q (mem_cons_of_mem _ hq) p mem_cons_self)

end Crown.Frame.Sight
