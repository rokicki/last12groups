import Crown.Crop
/-! Numeric description of an old disk. The list of interior degrees
counts one entry for each completely removed star. -/
namespace Crown.Frame
open List Col
open Class12 (D Row Rows Paint par par_perm Integral Exact roll roll_perm
  Motion Rotates Rotations on_set injective_on map_extends nodup_cons_parts
  row_sub allperm par_point par_map par_xor par_agree)
variable {d : Job} {F : Frame d} {u : F.Names} {P Q : Rows} {r s : Row} {n : Int}


structure Sketch where
  rim : List Slice
  core : List Nat
  bills : List Stamp
  deriving DecidableEq, Repr, Inhabited

def Clues.first (p : Clues) :=
  Clues.batch p 1 (p.length-1) ++ [(Clues.atGap p 0).stamp]

def pairSketch (p q : Clues) : Sketch :=
  ⟨Clues.segment p q 1 ++ Clues.segment q p 1,[q.length,p.length],
    Clues.batch q 1 (q.length-2) ++ Clues.first p⟩

def triSketch (p q r : Clues) : Sketch :=
  ⟨Clues.segment p r 2 ++ (Clues.segment q p 2 ++ Clues.segment r q 2),
    [r.length,q.length,p.length],
    Clues.batch r 2 (r.length-3) ++ (Clues.batch q 2 (q.length-2) ++ Clues.first p)⟩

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

def Sound (T : Net F) (L : List Bay) := ∀ w ∈ L, T.ok w.1 ∧ 0 < w.2

structure Shows (T : Net F) (U : Sketch) (L : List Bay) (I : List Ray) : Prop where
  cut : T.Opened L U.bills (I.flatMap T.filled)
  inside : ∀ a ∈ I, T.ok a
  sound : T.Sound L
  rim : L.map T.look = U.rim
  core : I.map T.val = U.core

def Has (T : Net F) (U : Sketch) : Prop := ∃ L I, T.Shows U L I

theorem Sound.app (p : T.Sound L) (q : T.Sound M) : T.Sound (L++M) :=
  forall_mem_append.mpr ⟨p,q⟩

theorem sound_cons {w : Bay} :
    T.Sound (w::L) ↔ (T.ok w.1 ∧ 0 < w.2) ∧ T.Sound L := forall_mem_cons

theorem sound_strip (ha : T.ok a) : T.Sound (T.strip a k m) := by
  intro w h
  obtain ⟨j,_,_,rfl⟩ := strip_in.mp h
  exact ⟨ha.tip j,Nat.zero_lt_succ _⟩

theorem sound_across (ha : T.ok a) : T.Sound (T.acrossRim a) :=
  sound_cons.mpr ⟨⟨ha.tip _,Nat.zero_lt_succ _⟩,sound_strip ha⟩

theorem sound_section (ha : T.ok a) : T.Sound (T.sectionRim a) :=
  sound_cons.mpr ⟨⟨ha.tip _,Nat.zero_lt_succ _⟩,sound_strip ha⟩

theorem first_data (ha : T.ok a) :
    Clues.first (T.clues a)=T.firstStamps a := by
  have v := ha.size
  rw [Clues.first,clues_len,batch_data (by omega),gap_data (by omega)]
  rfl

theorem show_pair (ha : T.ok a) : T.Shows (pairSketch (T.clues a) (T.clues a.rev))
    (T.acrossRim a ++ T.acrossRim a.rev) [a.rev,a] := by
  have v := ha.rev.size
  refine ⟨?_,?_,(sound_across ha).app (sound_across ha.rev),?_,?_⟩
  · simp only [pairSketch,clues_len,first_data ha,batch_data (T:=T) (a:=a.rev) (k:=1)
      (m:=T.val a.rev-2) (by omega),flatMap_cons,flatMap_nil,append_nil]
    exact ha.both
  · simp only [forall_mem_cons,not_mem_nil,false_implies,implies_true,and_true]
    exact ⟨ha.rev,ha⟩
  · rw [map_append,half_data ha,half_data ha.rev,Ray.rev_rev];rfl
  · simp [pairSketch]

theorem Triple.show_tri (g : T.Triple a b c) :
    T.Shows (triSketch (T.clues a) (T.clues b) (T.clues c))
      (T.sectionRim a ++ (T.sectionRim b ++ T.sectionRim c)) [c,b,a] := by
  have v := g.middle.size
  have u := g.last.size
  refine ⟨?_,?_,(sound_section g.first).app
    ((sound_section g.middle).app (sound_section g.last)),?_,?_⟩
  · simp only [triSketch,clues_len,first_data g.first,flatMap_cons,flatMap_nil,append_nil]
    rw [batch_data (by omega),batch_data (by omega)]
    have k : T.ray b 2=T.spin a.rev := congrArg T.spin g.spoke
    rw [k,show T.val b=T.val a.rev from congrArg deg g.neighbor.symm]
    exact g.three
  · simp only [forall_mem_cons,not_mem_nil,false_implies,implies_true,and_true]
    exact ⟨g.last,g.middle,g.first⟩
  · rw [map_append,map_append,g.segment_data,g.rotate.segment_data,g.rotate.rotate.segment_data];rfl
  · simp [triSketch]
end


end Net
end Crown.Frame
