import Five.Explore
/-! Relating a search result to the two actual spheres. -/
namespace Crown.Frame.Sight
open List Col
variable {α : Type} {u v : Nat} {c : Col} {s t : Tone}

variable {W : World α} {a : α} {k m : Cell} {L : List Fact}

variable {B : Board} {M : Atlas} {r p q : Spot} {G : List Spot} {A : List Nat}

open Orb
open Class12 (Rows Row)
variable {u0 : five.Names} {P Q : Rows} {n : Int} {axis : Col} {V : List Chip} {S : Schema}

structure Mounted (W : World α) (u0 : five.Names) (P Q : Rows) (axis : Col) where
  tile : α → Chip
  present : ∀ x, (tile x).present u0 P Q
  fixed : ∀ x t, (W.tone x).first = t → (W.tone x).last = t → (tile x).ink = hue axis t
  near : ∀ x c, Chip.near u0 (tile (W.step x c)) (tile x) (rot axis c)

namespace Mounted
variable (D : Mounted W u0 P Q axis) (a : α) (V : List Chip)
def pair (p : Spot) : Branch := ⟨D.tile (W.locate a p.atNode),extract V p.num⟩

variable {a V}

theorem valid (ok : Board.Known B W a) (fit : p.fits B M) :
    p.num < M.size ∧ (D.tile (W.locate a p.atNode)).ink = hue axis (p.ink M) := by
  rw [Spot.fits,Bool.and_eq_true,decide_eq_true_eq] at fit
  refine ⟨fit.1,?_⟩
  have t := fit.2
  split at t
  next s e =>
    rw [Bool.and_eq_true,beq_iff_eq,beq_iff_eq] at t
    have g := (ok.get _).1 s e
    exact D.fixed _ _ (by rw [g,t.1]) (by rw [g,t.2])
  · contradiction

theorem lawful (h : AtlasMap M axis S V) (r : Relabel)
    (ok : Board.Known B W a) (fit : p.fits B M) :
    Branch.lawful u0 (S.name r) P Q (S.lines true) (S.lines false) (D.pair a V p) := by
  obtain ⟨b,e⟩ := D.valid ok fit
  exact ⟨D.present _,Schema.present h.good r (h.mem b),e.trans (h.ink b).symm⟩

theorem follows (h : AtlasMap M axis S V) (r : Relabel)
    (ok : Board.Known B W a) (z : q.child B M p) :
    Branch.follows u0 (S.name r) (D.pair a V q) (D.pair a V p) := by
  obtain ⟨c,_,e⟩ := mem_filterMap.mp z.2
  obtain ⟨j,lt,rfl⟩ := Option.map_eq_some_iff.mp e
  have l := (ok.get _).2 _ _ lt
  have b := (D.valid ok z.1).1
  exact ⟨rot axis c,show Chip.near u0 (D.tile (W.locate a j)) _ (rot axis c) from
    l ▸ D.near (W.locate a p.atNode) c,h.near b c r⟩

theorem nd (h : AtlasMap M axis S V) (r : Relabel) (ok : Board.Known B W a)
    (v : ∀ p ∈ G, p.fits B M) (nd : (G.map Spot.num).Nodup) :
    ((G.map (D.pair a V)).map (fun q => q.copy.line.map (S.name r))).Nodup := by
  rw [map_map]
  unfold Nodup
  rw [pairwise_map]
  apply Pairwise.imp_of_mem _ (pairwise_map.mp nd)
  intro p q hp hq z e
  have l := (D.valid ok (v _ hp)).1
  have t := (D.valid ok (v _ hq)).1
  exact z (h.unique l t (Schema.unique h.good r (h.mem l) (h.mem t) e))

theorem root (h : AtlasMap M axis S V) (m : Minimal u0 P Q n) (ok : Board.Known B W a)
    (k : p.fits B M) :
    ∃ r, Branch.agree u0 (S.name r) (D.pair a V p) := by
  obtain ⟨b,e⟩ := D.valid ok k
  obtain ⟨g,t⟩ := (D.present _).found m.toMapPair five_sep
    (a:=D.tile (W.locate a p.atNode))
  obtain ⟨r,c⟩ := Orb.align (S.base (extract V p.num)) g
  refine ⟨r,?_⟩
  change (D.tile _).line.map u0 = (extract V p.num).line.map (S.name r)
  rw [t,Schema.face r (all_eq_true.mp h.good.1 _ (h.mem b)),c,e,h.ink b]
  rfl
end Mounted

end Crown.Frame.Sight
