import Five.Schema
import Five.Axes

/-! The same small search table works in all three choices of color
coordinates. Check each identification with a model separately. -/
namespace Crown.Frame.Sight
open List Col
variable {α : Type} {u v : Nat} {c : Col} {s t : Tone}

open Orb

structure Entry where
  val : Ink
  l : Nat
  m : Nat
  r : Nat
  deriving Repr, Inhabited

def Entry.through (e : Entry) : Col → Nat
  | .x => e.l
  | .y => e.m
  | .z => e.r

abbrev Atlas := Array Entry
def item (M : Atlas) (i : Nat) := M[i]?.getD default
def hop (M : Atlas) (i : Nat) (c : Col) := (item M i).through c
def extract (v : List Chip) (j : Nat) : Chip := v[j]?.getD ⟨false,.o,[]⟩

def Adj (i : Col) (a b : Chip) : Prop :=
  a.pos = !b.pos ∧ ∃ e ∈ a.line, e ∈ b.line ∧ Orb.color e = i

instance (i : Col) (a b : Chip) : Decidable (Adj i a b) := by unfold Adj;infer_instance

structure AtlasMap (M : Atlas) (i : Col) (S : Schema) (v : List Chip) : Prop where
  good : S.valid
  distinct : v.Nodup
  range : M.size = v.length
  live : ∀ j ∈ List.range M.size, extract v j ∈ S.faces ∧
    (extract v j).ink = hue i (item M j).val ∧
    ∀ c ∈ colors, hop M j c < M.size ∧ Adj (rot i c) (extract v (hop M j c)) (extract v j)

def test (M : Atlas) (i : Col) (S : Schema) (p : List Nat) : Prop :=
  let v := p.filterMap (fun j => S.faces[j]?)
  v.Nodup ∧ M.size = v.length ∧ ∀ j ∈ List.range M.size, extract v j ∈ S.faces ∧
    (extract v j).ink = hue i (item M j).val ∧
    ∀ c ∈ colors, hop M j c < M.size ∧ Adj (rot i c) (extract v (hop M j c)) (extract v j)

instance (M : Atlas) (i : Col) (S : Schema) (p : List Nat) :
    Decidable (test M i S p) := by unfold test;dsimp only;infer_instance

def Certified (M : Atlas) := ∀ i, ∃ S v, AtlasMap M i S v

variable {S : Schema} {M : Atlas} {i j k : Nat} {b : Col} {V : List Chip}
theorem checked (g : S.valid) (h : test M b S p) : ∃ v, AtlasMap M b S v :=
  ⟨_,g,h.1,h.2.1,h.2.2⟩

namespace AtlasMap
variable (h : AtlasMap M b S V)
include h
theorem mem (hi : i < M.size) : extract V i ∈ S.faces :=
  (h.live i (mem_range.mpr hi)).1

theorem ink (hi : i < M.size) : (extract V i).ink = hue b (item M i).val :=
  (h.live i (mem_range.mpr hi)).2.1

theorem small (hi : i < M.size) (c : Col) : hop M i c < M.size :=
  ((h.live i (mem_range.mpr hi)).2.2 c (in_colors c)).1

theorem near (hi : i < M.size) (c : Col) (p : Relabel) :
    Chip.near (S.name p) (extract V (hop M i c)) (extract V i) (rot b c) :=
  ((h.live i (mem_range.mpr hi)).2.2 c (in_colors c)).2

theorem unique (hi : i < M.size) (hj : j < M.size)
    (e : extract V i = extract V j) : i = j := by
  rw [h.range] at hi hj
  apply (Nodup.getElem?_inj hi h.distinct).mp
  simpa only [extract,getElem?_eq_getElem hi,getElem?_eq_getElem hj,
    Option.getD_some,Option.some.injEq] using e
end AtlasMap

end Crown.Frame.Sight
