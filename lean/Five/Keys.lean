import Five.Pace

/-! Every genuine key has a positive index, determined at the
low endpoint when there is one. -/
namespace Crown.Frame.Sight
open List Col
variable {α : Type} {u v : Nat} {c : Col} {s t : Tone}

open Class12 (roll)


def Low.keyAt (g : Low) (k : Nat) := ((g.fromPos k).bare (forward k)).key

def keyTest (L : Book Low) (D : Book Key) :=
  surfKeys D && L.indices.all fun i =>
    let g := L.get i
    (range g.n).all fun k => D.hit (g.keyAt k) && decide (0 < D.ix (g.keyAt k))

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


variable {L : Book Low} {D : Book Key} {m : Catalog} {l : List Star}

theorem low_n (T : Net F) (a : Ray) (dir : Bool) :
    (T.actualLow dir a).n = T.val a := view_len _ _ _ _

theorem actual_key (ha : T.ok a) (e : a.2=true) (v : T.val a ≤ 6) (dir : Bool) (k : Nat) :
    (T.actualLow dir a).keyAt k = (T.identifier (T.pace dir a k)).key := by
  rw [Low.keyAt,actual_pos ha,← pace_snd e T dir k]
  exact actual_bare (ha.pace dir k) (by rw [pace_val ha];exact v) dir

theorem low_key (t : T.Best) (g : T.Avoids B) (p : complete (Std.HashSet.ofList l))
    (q : listTest m) (u : collect l m B L) (y : keyTest L D)
    (ha : T.ok a) (v : T.val a ≤ 6) :
    D.hit (T.identifier a).key ∧ 0 < D.ix (T.identifier a).key := by
  obtain ⟨b,dir,h,w⟩ := anchor p t ha (by omega)
  have v' : T.val b ≤ 6 := by rw [val,h];exact v
  have z := Book.found (identified q t g w v' u)
  obtain ⟨k,n,d⟩ := pace_all w.1 ha h.symm dir
  have c := all_eq_true.mp ((Bool.and_eq_true _ _).mp y).2 _ (mem_range.mpr z.1)
  simp only [z.2,low_n,actual_key w.1 w.2.1 v'] at c
  have r := all_eq_true.mp c k (mem_range.mpr n)
  simpa only [d,Bool.and_eq_true,decide_eq_true_eq] using r

theorem key_exists (t : T.Best) (g : T.Avoids B) (p : complete (Std.HashSet.ofList l))
    (q : listTest m) (u : collect l m B L) (y : keyTest L D) (ha : T.ok a) :
    D.hit (T.identifier a).key ∧ 0 < D.ix (T.identifier a).key := by
  by_cases v : T.val a ≤ 6
  · exact low_key t g p q u y ha v
  by_cases w : T.val a.rev ≤ 6
  · rw [← id_rev];exact low_key t g p q u y ha.rev w
  have m := even_val ha
  have n := even_val ha.rev
  unfold even4 at m n
  have j := (Bool.and_eq_true _ _).mp y |>.1
  by_cases e : a.2=true
  · exact far_key j ha e (by omega) (by omega)
  rw [← id_rev]
  exact far_key j ha.rev (by simp [e]) (by omega) (by rw [Ray.rev_rev];omega)

end


end Net
end Crown.Frame
