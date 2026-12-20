import Five.Third

/-! Every suggested ban has to be justified. It is harmless to
miss suggestions. The final edge test only uses the proved ones. -/
namespace Crown.Frame.Sight
open List Col
variable {α : Type} {u v : Nat} {c : Col} {s t : Tone}

open Class12 (roll)

variable {P : Fees} {C : Registry} {S : Stock} {b : Bundle} {p : Pin} {G : Graph} {e : Line}


def readCoupling (n : Nat) : Coupling :=
  ((n%131072,n/131072%8),(n/1048576%131072,n/137438953472%8))

def suggestions := (Packet.read (include_str "../cert/ban5.txt")).map readCoupling
def rejected (C : Registry) := C.filterBans suggestions

end Crown.Frame.Sight

namespace Crown.Frame
open List Col
open Class12 (D Row Rows Paint par par_perm Integral Exact roll roll_perm
  Motion Rotates Rotations on_set injective_on map_extends nodup_cons_parts
  row_sub allperm par_point par_map par_xor par_agree)

namespace Net
variable {T : Net five} {i j : D}
variable {a b c : Ray}

noncomputable section
open Classical

open Sight
variable {i0 : Col}
variable {sense : Bool} {axis : Col}

variable {k : Nat} {w : List Nat}

variable {i : Col} {h : Bool} {B : Bans}

variable {C : Registry} {H : Hub} {v u0 : Reader} {l : List Reader} {j : Nat}
variable {A : Layout T C} {p u : Pin} {o : Parcel}


variable {S : Stock} {P : Fees} {f : Bool} {x : Clip}
variable {q : Pin} {N : Blocks} {ps : List Coupling} {d : Bool}

def Miss (T : Net five) (C : Registry) (s : Coupling) :=
  ∀ a b d, T.OnPin C a s.1 b → T.OnPin C a.rev s.2 d → False

theorem Safe.insert {s : Coupling} (h : T.Safe C N) (e : T.Miss C s) :
    T.Safe C (insertBoth N s) := by
  intro a p q b d x y g
  simp only [insertBoth,Std.HashSet.mem_insert,beq_iff_eq] at g
  rcases g with g|g|g
  · have k : s=(q,p) := by simpa using congrArg Prod.swap g
    subst s;exact e _ _ _ y (by rw [Ray.rev_rev];exact x)
  · subst s;exact e _ _ _ x y
  · exact h _ _ _ _ _ x y g

theorem Safe.direct (h : T.Safe C N)
    (g : ∀ v ∈ ps, C.directClash v.1 v.2) : T.Safe C (ps.foldl insertBoth N) := by
  induction ps generalizing N with
  | nil => exact h
  | cons a l ih =>
    rw [forall_mem_cons] at g
    apply ih _ g.2
    apply h.insert
    intro b d e x y
    have v := g.1
    rw [x.clear y] at v;contradiction

theorem Safe.indirect (h : T.Safe C N) (t : T.Ready C) (ps : List Coupling) :
    T.Safe C (ps.foldl (C.update C.pinIndex) N) := by
  induction ps generalizing N with
  | nil => exact h
  | cons a l ih =>
    apply ih
    rw [Registry.update]
    split
    · exact h
    next g => exact h.insert fun _ _ _ x y => g (all_eq_true.mpr fun d _ => h.third t x y d)

theorem Safe.verified (t : T.Ready C) : T.Safe C (rejected C) := by
  have e : T.Safe C ∅ := by intro a p q x y u v; simp
  unfold rejected Registry.filterBans
  simp only [List.partition_eq_filter_filter]
  apply Safe.indirect _ t
  apply e.direct
  intro p h
  exact (mem_filter.mp h).2

end


end Net
end Crown.Frame
