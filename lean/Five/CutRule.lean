import Five.Candidates

/-! A zero-sum sector can be cut. Record the comparison using
degrees capped at eight at the two endpoints. Zero in the degree
list denotes an unspecified value. -/
namespace Crown.Frame.Sight
open List Col
variable {α : Type} {u v : Nat} {c : Col} {s t : Tone}

open Class12 (roll)

def degrees (mark : Bool) (n : Nat) :=
  if n=0 then (if mark then [4] else [6,8]) else [n]

def degreeAt (w : List Nat) (j : Nat) := w[j]?.getD 0

def compareCut (n k x y : Nat) : Bool :=
  decide (¬ (0 < Net.dif n k x y 4 ∨ Net.dif n k x y 4 = 0 ∧
    (0 < Net.dif n k x y 6 ∨ Net.dif n k x y 6 = 0 ∧ 0 < Net.dif n k x y 8)))

def jump (i : Col) (p : Clue) :=
  if p.pos then -entry .C5 p.after i else entry .C5 p.after i

def checkCut (i : Col) (w : List Nat) (L : Clues) (k : Nat) :=
  let a := L.headD default
  let b := L[k]?.getD default
  if 4 ≤ k ∧ k+4 ≤ L.length ∧ k%2=0 ∧ ((L.take k).map (jump i)).sum = 0 then
    !(a.after == b.prior) && !(b.after == a.prior) &&
    (!(k == 4) || (L.take k).tail.all (fun p => !p.mark)) &&
    (degrees a.mark (degreeAt w 0)).any fun x =>
      (degrees b.mark (degreeAt w k)).any (fun y => compareCut L.length k x y)
  else true

def allowed (i : Col) (h : Bool) (l : Star) (w : List Nat) :=
  let p := readings i h l
  !p.isEmpty && p.all (fun L => (range l.length).all (checkCut i w L))

end Crown.Frame.Sight

namespace Crown.Frame
open List Col
open Class12 (D Row Rows Paint par par_perm Integral Exact roll roll_perm
  Motion Rotates Rotations on_set injective_on map_extends nodup_cons_parts
  row_sub allperm par_point par_map par_xor par_agree)
variable {F : Frame .C5} {u : F.Names} {P Q : Rows} {r s : Row} {n : Int}

namespace Net
variable {T : Net F} {i j : D}
variable {a b c : Ray}

noncomputable section
open Classical

open Sight
variable {i0 : Col}
variable {sense : Bool} {axis : Col}

variable {k : Nat} {w : List Nat}

theorem take_walk {α : Type} (f : α → α) (a : α) {k n : Nat} (h : k ≤ n) :
    (walk f a n).take k = walk f a k := by
  conv => lhs;rw [← Nat.add_sub_of_le h,walk_add]
  exact take_left' (by simp)

theorem even_val (ha : T.ok a) : even4 (T.val a) :=
  ⟨ha.size,by unfold val deg;omega⟩

def known (T : Net F) (a : Ray) (w : List Nat) :=
  ∀ j < T.val a, degreeAt w j = 0 ∨ degreeAt w j = min (T.val (T.ray a j).rev) 8

theorem use_degree {r₀ : Nat} (ha : T.ok a) (g : r₀ = 0 ∨ r₀ = min (T.val a) 8) :
    min (T.val a) 8 ∈ degrees (T.val a == 4) r₀ := by
  have z := even_val ha
  simp only [degrees,beq_iff_eq]
  unfold even4 at z
  split <;> first | split | skip
  all_goals simp <;> omega

theorem clues_take (ha : T.ok a) (lt : k ≤ T.val a) :
    ((T.clues a).take k).map (Sight.jump (T.base a)) = (walk T.spin a k).map T.jumpR := by
  rw [clues,ring,← map_take,take_walk _ _ lt,map_map]
  apply map_inj_left.mpr
  intro b hb
  obtain ⟨j,_,rfl⟩ := walk_in.mp hb
  have z := same_origin (ha.adv j) ha (ha.loc j)
  change Sight.jump (T.base a) (T.clue (T.ray a j)) = T.jumpR (T.ray a j)
  simp only [Sight.jump,clue,jumpR]
  rw [z]
  split <;> simp_all

theorem clues_at (_ha : T.ok a) (lt : k < T.val a) :
    (T.clues a)[k]?.getD default = T.clue (T.ray a k) := by
  rw [clues,ring,getElem?_map,getElem?_eq_getElem (by simp [lt]),walk_get lt]
  rfl

theorem clues_first (ha : T.ok a) : (T.clues a).headD default = T.clue a :=
  ring_head ha _

end


end Net
end Crown.Frame
