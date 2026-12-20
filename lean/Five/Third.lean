import Five.Sides

/-! An indirect incompatibility. A low third vertex must supply
two consecutive spokes on the same triangle. Earlier exclusions
may already prevent one or both identifications. -/
namespace Crown.Frame.Sight
open List Col
variable {α : Type} {u v : Nat} {c : Col} {s t : Tone}

open Class12 (roll)

variable {P : Fees} {C : Registry} {S : Stock} {b : Bundle} {p : Pin} {G : Graph} {e : Line}


abbrev Blocks := Std.HashSet Coupling
abbrev PinIndex := Std.HashMap Int (List Pin)

def Registry.pinIndex (C : Registry) := indexBy C.signedAt C.pins

def Registry.openPair (C : Registry) (N : Blocks) (p q : Pin) :=
  C.signedAt p == -C.signedAt q && !N.contains (p,q)

def Registry.third (C : Registry) (m : PinIndex) (N : Blocks)
    (p q : Pin) (f : Bool) :=
  let u := C.pick p f
  let v := C.pick q f
  let x := C.nextBit p f
  let y := C.nextBit q f
  !C.atLow u || (choices m (-C.signedAt u)).any fun w =>
    C.openPair N u w && C.nextBit w x == y && C.openPair N (C.pick w x) v

def insertBoth (N : Blocks) (x : Coupling) := (N.insert x).insert x.swap

def Registry.update (C : Registry) (m : PinIndex) (N : Blocks) (x : Coupling) :=
  if (signs.all (C.third m N x.1 x.2)) then N else insertBoth N x

def Registry.filterBans (C : Registry) (l : List Coupling) :=
  let (direct,rest) := l.partition fun p => C.directClash p.1 p.2
  let N := direct.foldl insertBoth ∅
  rest.foldl (C.update C.pinIndex) N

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

def Safe (T : Net five) (C : Registry) (N : Blocks) :=
  ∀ a p q s d, T.OnPin C a p s → T.OnPin C a.rev q d → (p,q) ∉ N

theorem Safe.pair (h : T.Safe C N) (x : T.OnPin C a p sense) (y : T.OnPin C a.rev q d) :
    C.openPair N p q := by
  simp [Registry.openPair,x.raw,y.raw,h _ _ _ _ _ x y]

theorem Safe.same (h : T.Safe C N) (t : T.Ready C)
    (x : T.OnPin C a p sense) (y : T.OnPin C a.rev q d) (dir : Bool) :
    C.third C.pinIndex N p q (T.frontBit dir a) := by
  have F := x.move dir
  have G := y.move (!dir)
  rw [bit_rev,Bool.not_not] at G
  unfold Registry.third
  by_cases u : C.atLow (C.pick p (T.frontBit dir a))
  · obtain ⟨r,e,w⟩ := pin_exists t F.1.ok.rev (F.1.neighbor_low u)
    have m := index_mem C.signedAt w.mem
    have eq : C.signedAt r = -C.signedAt (C.pick p (T.frontBit dir a)) := by
      rw [w.raw,F.1.raw,naked_rev]
    rw [eq] at m
    refine (Bool.or_eq_true _ _).mpr (.inr (any_eq_true.mpr ⟨r,m,?_⟩))
    have L := w.move dir
    have a0 := bit_rev T (!dir) (T.sweep dir a)
    rw [Bool.not_not] at a0
    rw [a0,over_flank x.ok,bit_rev] at L
    have g0 := G.1
    have j : C.openPair N (C.pick r (T.frontBit (!dir) (T.sweep dir a)))
        (C.pick q (T.frontBit dir a)) := by
      apply h.pair L.1 (d:=d)
      rw [Ray.rev_rev];exact g0
    simp only [F.2,G.2,L.2,h.pair F.1 w,j,beq_self_eq_true,Bool.and_self]
  · exact (Bool.or_eq_true _ _).mpr (.inl (by simp [u]))

theorem Safe.third (h : T.Safe C N) (t : T.Ready C)
    (x : T.OnPin C a p sense) (y : T.OnPin C a.rev q d) (f : Bool) :
    C.third C.pinIndex N p q f := by
  rcases (by decide : ∀ a b : Bool, a=b ∨ a=(!b)) f (T.frontBit true a) with rfl|rfl
  · exact h.same t x y true
  · rw [← bit_flip x.ok];exact h.same t x y false

end


end Net
end Crown.Frame
