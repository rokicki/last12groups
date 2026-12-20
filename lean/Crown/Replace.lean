import Crown.Match
/-! A successful numerical test contradicts minimality. -/
namespace Crown.Frame
open List Col
open Class12 (D Row Rows Paint par par_perm Integral Exact roll roll_perm
  Motion Rotates Rotations on_set injective_on map_extends nodup_cons_parts
  row_sub allperm par_point par_map par_xor par_agree)
variable {d : Job} {F : Frame d} {u : F.Names} {P Q : Rows} {r s : Row} {n : Int}

def beats (d : Job) (U : Sketch) (G : Panel) : Bool :=
  let old := score U.bills
  let new := score G.bills
  G.rim.map Pip.profile == U.rim.map (Slice.profile d) &&
  new (amount d) == old (amount d) &&
  (decide (new (prime d) < old (prime d)) ||
    (new (prime d) == old (prime d) &&
      (decide (new (second d) < old (second d)) ||
        (new (second d) == old (second d) &&
          decide (points U.core + losses U.rim (widths G.rim) < points G.core)))))

def improves (d : Job) (U : Sketch) (p : Program) : Bool :=
  match p.run d with
  | none => false
  | some G => beats d U G

def pairChange (d : Job) (a b : Clues) (i : Option Nat) (p : Program) : Bool :=
  let U := pairSketch a b
  match i with
  | none => improves d U p
  | some n => match U.more n with
    | none => false
    | some V => improves d V p

def triChange (d : Job) (a b c : Clues) (p : Program) := improves d (triSketch a b c) p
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

variable {U V : Sketch} {I : List Ray}

variable {G : Panel} {p : Program}

theorem Has.no_gain (h : T.Has U) (t : T.Best) (g : G.Built d) (w : beats d U G) :
    False := by
  simp only [beats,Bool.and_eq_true,beq_iff_eq,Bool.or_eq_true,decide_eq_true_eq] at w
  obtain ⟨L,I,s⟩ := h
  obtain ⟨Q,m,k,y⟩ := more_rows T.heap G.core.length
  obtain ⟨D,v,z⟩ := s.cut.compare t (s.payment g w.1.1 m) w.1.2
  have e := s.length w.1.1
  have l : L.length=(widths G.rim).length := by rw [widths,length_map,e]
  have j := count_gain s l v m k y
  unfold Compare at z
  rcases w with ⟨_,x|⟨x,u|⟨u,r⟩⟩⟩
  · omega
  · omega
  · rcases z with z|⟨_,z|⟨_,z⟩⟩
    · omega
    · omega
    · exact z (j r)

theorem Has.no_change (h : T.Has U) (t : T.Best) (w : improves d U p) : False := by
  unfold improves at w
  split at w
  · contradiction
  next k => exact h.no_gain t (Program.built k) w

theorem pair_rule (ha : T.ok a) (t : T.Best) {i : Option Nat}
    (w : pairChange d (T.clues a) (T.clues a.rev) i p) : False := by
  unfold pairChange at w
  dsimp only at w
  split at w
  · exact Has.no_change ⟨_,_,show_pair ha⟩ t w
  · split at w
    · contradiction
    next m => exact (extra_pair ha _ m).no_change t w

theorem Triple.tri_rule (g : T.Triple a b c) (t : T.Best)
    (w : triChange d (T.clues a) (T.clues b) (T.clues c) p) : False :=
  Has.no_change ⟨_,_,g.show_tri⟩ t w
end


end Net
end Crown.Frame
