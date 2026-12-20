import Five.Mounted
import Five.Guide00
import Five.Guide01
import Five.Guide10
import Five.Guide11

/-! The executable test on the partial dual graph. -/
namespace Crown.Frame.Sight
open List Col
variable {α : Type} {u v : Nat} {c : Col} {s t : Tone}

variable {W : World α} {a : α} {k m : Cell} {L : List Fact}

variable {B : Board} {M : Atlas} {r p q : Spot} {G : List Spot} {A : List Nat}

open Orb
open Class12 (Rows Row)
variable {u0 : five.Names} {P Q : Rows} {n : Int} {axis : Col} {V : List Chip} {S : Schema}

theorem big_hue (axis : Col) (s : List Ink) : Duo.big (s.map (hue axis)) ↔ Duo.big s := by
  have k (t : Ink) : (cost .C5 (hue axis t)).2 = (cost .C5 t).2 := by
    cases axis <;> cases t <;> rfl
  simp only [Duo.big,length_map,map_map,Function.comp_def,k]

theorem impossible (D : Mounted W u0 P Q axis) (m : Minimal u0 P Q n)
    (ok : Board.Known B W a) (C : Certified M) (e : passes B M r) : False := by
  obtain ⟨S,V,h⟩ := C axis
  rw [passes,Bool.and_eq_true,decide_eq_true_eq] at e
  obtain ⟨z,b⟩ := e
  obtain ⟨hs,nd,t⟩ := reaches z
  obtain ⟨p,root⟩ := D.root h m ok z
  obtain ⟨N,pr⟩ := Schema.sphere h.good p
  have ct := D.nd h p ok hs nd
  have valid : ∀ q ∈ (r::reached B M r).map (D.pair a V),
      Branch.lawful u0 (S.name p) P Q (S.lines true) (S.lines false) q := by
    intro q hq
    obtain ⟨s,l,rfl⟩ := mem_map.mp hq
    exact D.lawful h p ok (hs s l)
  rw [map_cons] at ct valid
  have no := Branch.bound m N five_sep pr valid root (t.span
    (fun _ _ => D.follows h p ok) (fun _ _ _ _ => D.follows h p ok)) ct
  apply no
  have eq : ((r::reached B M r).map (D.pair a V)).map (fun q => q.copy.ink) =
      ((r::reached B M r).map (Spot.ink M)).map (hue axis) := by
    rw [map_map,map_map]
    exact map_inj_left.mpr (fun q hq => h.ink (D.valid ok (hs _ hq)).1)
  rw [← map_cons,eq,big_hue]
  exact b

def models := [atlas00,atlas01,atlas10,atlas11]

theorem model_certified (h : M ∈ models) : Certified M := by
  simp only [models,mem_cons,not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact atlas00_certified
  · exact atlas01_certified
  · exact atlas10_certified
  · exact atlas11_certified

def matchAt (B : Board) (base : Nat) : Bool :=
  models.any fun M => (List.range M.size).any fun i => passes B M ⟨base,i⟩

def clash (L : List Fact) (roots : Option (List Nat)) : Bool :=
  match Board.overlay L with
  | none => true
  | some B => (roots.getD B.keys).any (matchAt B)

theorem safe (D : Mounted W u0 P Q axis) (m : Minimal u0 P Q n)
    (h : Truth W a L) (roots : Option (List Nat)) : clash L roots = false := by
  obtain ⟨B,e,ok⟩ := Board.certified h
  rw [clash,e]
  apply Bool.eq_false_iff.mpr
  intro k
  obtain ⟨i,_,hi⟩ := any_eq_true.mp k
  obtain ⟨M,g,t⟩ := any_eq_true.mp hi
  obtain ⟨j,_,q⟩ := any_eq_true.mp t
  exact impossible D m ok (model_certified g) q

end Crown.Frame.Sight
