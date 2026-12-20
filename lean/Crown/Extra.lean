import Crown.Expansion
/-! Input indices for the extra four refer only to rim positions. -/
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

variable {U V : Sketch} {I : List Ray}

theorem Shows.pivoted (h : T.Shows U L I) (i : Nat) :
    T.Shows {U with rim := pivot i U.rim} (pivot i L) I := by
  have e := take_append_drop i L
  have y : T.Opened (L.take i ++ L.drop i) U.bills (I.flatMap T.filled) := e.symm ▸ h.cut
  have p : T.Sound (L.take i ++ L.drop i) := e.symm ▸ h.sound
  refine ⟨y.turn,h.inside,?_,?_,h.core⟩
  · unfold Sound at *
    exact forall_mem_append.mpr (forall_mem_append.mp p).symm
  · rw [map_pivot,h.rim]

theorem Shows.add (h : T.Shows U L I) (w : Round T.Linked L) (s : T.Solo L)
    (m : U.addOn U.rim=some V) : T.Has V := by
  rw [<-h.rim] at m
  obtain _|⟨⟨c,n⟩,_|⟨⟨a,k⟩,_|⟨⟨b,r⟩,L⟩⟩⟩ := L <;> try contradiction
  have v : T.val a=4 := by
    by_cases u : T.val a=4
    · exact u
    · simp [Sketch.addOn,look,u,guard] at m
      exact nomatch (show none=some V from m)
  have l : (T.look (a,k)).mark = true := by simp [look,v]
  simp only [Sketch.addOn,map_cons,l,guard,↓reduceIte,pure,bind,Option.bind] at m
  cases k with
  | zero => exact nomatch (show none=some V from m)
  | succ k =>
    cases k with
    | zero => exact nomatch (show none=some V from m)
    | succ k =>
      cases k with
      | zero =>
        obtain rfl := Option.some.inj m
        exact expand_two h w s v
      | succ k =>
        cases k with
        | zero =>
          obtain rfl := Option.some.inj m
          exact expand_three h w s v
        | succ => exact nomatch (show none=some V from m)

theorem Shows.extend (h : T.Shows U L I) (w : Round T.Linked L) (s : T.Solo L)
    (i : Nat) (m : U.more i=some V) : T.Has V := by
  have j := h.pivoted i
  refine j.add ?_ ?_ m
  · apply Round.turn
    rwa [take_append_drop]
  · apply Solo.turn
    rwa [take_append_drop]

theorem extra_pair (ha : T.ok a) (i : Nat)
    (m : (pairSketch (T.clues a) (T.clues a.rev)).more i=some V) : T.Has V :=
  (show_pair ha).extend (pair_links ha) (fun _ => one_mark ha) i m
end


end Net
end Crown.Frame
