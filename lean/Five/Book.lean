import Five.Rounds

/-! A total table plus an optional inverse table. All uses of the
inverse to restrict a search must be justified by a round trip. -/
namespace Crown.Frame.Sight
open List Col
variable {α : Type} {u v : Nat} {c : Col} {s t : Tone}

open Class12 (roll)


structure Book (α : Type) [BEq α] [Hashable α] where
  cells : Array α
  ids : Std.HashMap α Nat

namespace Book
variable [Inhabited α] [BEq α] [Hashable α]

def ofList (l : List α) : Book α := ⟨l.toArray,Std.HashMap.ofList l.zipIdx⟩
def ix (d : Book α) (a : α) : Nat := d.ids.getD a d.cells.size
def get (d : Book α) (i : Nat) : α := d.cells[i]?.getD default
def hit (d : Book α) (a : α) : Bool :=
  let i := d.ix a
  decide (i < d.cells.size) && d.get i == a

theorem found [LawfulBEq α] {d : Book α} {a : α} (e : d.hit a) :
    d.ix a < d.cells.size ∧ d.get (d.ix a) = a := by simpa [hit] using e

def indices (d : Book α) := range d.cells.size

end Book

def collect (l : List Star) (m : Catalog) (B : Bans) (D : Book Low) :=
  l.all fun w => !(decide (w.length ≤ 6)) || (lowCases m B w).all D.hit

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

variable {i : Col} {h : Bool} {B : Bans}

variable {m : Catalog} {l : List Star} {D : Book Low}

theorem identified (c : listTest m) (t : T.Best) (g : T.Avoids B)
    (ha : T.AtBasis (Std.HashSet.ofList l) sense a) (v : T.val a ≤ 6)
    (q : collect l m B D) :
    D.hit (T.actualLow sense a) := by
  have z : T.viewStar (T.base a) sense a ∈ l := contains_iff_mem.mp (Std.HashSet.mem_ofList.mp ha.2.2)
  unfold collect at q
  have k := pass_case q z
  simp only [view_len,decide_eq_true v,Bool.not_true,Bool.false_or] at k
  exact pass_case k (actual_cases c t g ha.1 ha.2.1 sense)

end


end Net
end Crown.Frame
