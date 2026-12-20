import Crown.Clues
/-! A contiguous part of a word read from the star of a vertex. -/
namespace Crown.Frame
open List Col
open Class12 (D Row Rows Paint par par_perm Integral Exact roll roll_perm
  Motion Rotates Rotations on_set injective_on map_extends nodup_cons_parts
  row_sub allperm par_point par_map par_xor par_agree)
variable {d : Job} {F : Frame d} {u : F.Names} {P Q : Rows} {r s : Row} {n : Int}


def crop {α : Type} (p : List α) (k n : Nat) := (p.drop k).take n

theorem crop_walk {α β : Type} {a : α} {f : α -> α} {g : α -> β} {n i j : Nat}
    (h : i+j≤n) : crop ((walk f a n).map g) i j =
      (walk f (advance f a i) j).map g := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_assoc,walk_add,walk_add f (advance f a i),map_append,map_append,crop]
  rw [drop_append_of_le_length (by simp),drop_of_length_le (by simp),nil_append,
    take_append_of_le_length (by simp),take_of_length_le (by simp)]

def Clues.atGap (p : Clues) (j : Nat) := (crop p j 1).headD default
def Clues.segment (p q : Clues) (i : Nat) :=
  (Clues.atGap p i).piece [(Clues.atGap q (q.length-1)).prior] ::
    (crop p (i+1) (p.length-(i+2))).map (fun u => u.piece [])
def Clues.batch (p : Clues) (i n : Nat) := ((crop p i n).map Clue.stamp).reverse
end Crown.Frame

namespace Crown.Frame
open List Col
open Class12 (D Row Rows Paint par par_perm Integral Exact roll roll_perm
  Motion Rotates Rotations on_set injective_on map_extends nodup_cons_parts
  row_sub allperm par_point par_map par_xor par_agree)
variable {d : Job} {F : Frame d} {u : F.Names} {P Q : Rows} {r s : Row} {n : Int}

namespace Net
variable {T : Net F} {i j : D}
variable {a b c : Ray}

noncomputable section
open Classical

open Tile Loop
variable {L M : List Bay} {m n₀ k i₀ j₀ : Nat} {K : List Stamp}

theorem gap_data (h : k < T.val a) :
    Clues.atGap (T.clues a) k = T.clue (T.ray a k) := by
  rw [Clues.atGap,clues,ring,crop_walk h]
  rfl

theorem last_data (ha : T.ok a) (hb : T.ok b) (g : T.spin b = a) :
    Clues.atGap (T.clues a) ((T.clues a).length-1) = T.clue b := by
  have h := ha.size
  rw [clues_len,gap_data (by omega)]
  have k : T.ray a (T.val a-1)=b := by
    apply spin_inj (ha.adv _) hb
    rw [g]
    change T.ray a (T.val a-1+1)=a
    rw [show T.val a-1+1=T.val a by omega,ha.read.2]
  rw [k]

theorem strip_data (ha : T.ok a) (h : k+2 ≤ T.val a) :
    (T.strip a (k+1) (T.val a-(k+2))).map T.look =
    (crop (T.clues a) (k+1) (T.val a-(k+2))).map (fun u => u.piece []) := by
  rw [clues,ring,look_strip ha,crop_walk (by omega)]

theorem batch_data (h : k+m ≤ T.val a) :
    Clues.batch (T.clues a) k m = T.takeStamps (T.ray a k) m := by
  rw [Clues.batch,clues,ring,crop_walk h,map_map]
  rfl

theorem half_data (ha : T.ok a) :
    (T.acrossRim a).map T.look = Clues.segment (T.clues a) (T.clues a.rev) 1 := by
  have g := triple ha
  have u := ha.size
  rw [acrossRim,Clues.segment,map_cons,last_data ha.rev g.middle g.spoke,clues_len,
    gap_data (by omega),look_three ha 0,tip_zero g,strip_data (k:=1) ha (by omega)]
  rfl

theorem Triple.segment_data (g : T.Triple a b c) :
    (T.sectionRim a).map T.look = Clues.segment (T.clues a) (T.clues c) 2 := by
  have h := g.first.size
  have z : T.spin (T.tip a 1) = c := (tip_spin g.first 1).trans g.2.1
  rw [sectionRim,Clues.segment,map_cons,last_data g.last (g.first.tip 1) z,clues_len,
    gap_data (by omega),look_three g.first 1,strip_data (k:=2) g.first (by omega)]
  rfl
end


end Net
end Crown.Frame
