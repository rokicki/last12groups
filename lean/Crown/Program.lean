import Crown.Attach
/-! Executable replay of a sequence of triangle attachments.
Indices move the next edge to the front after each addition. -/
namespace Crown.Frame
open List Col
open Class12 (D Row Rows Paint par par_perm Integral Exact roll roll_perm
  Motion Rotates Rotations on_set injective_on map_extends nodup_cons_parts
  row_sub allperm par_point par_map par_xor par_agree)
variable {d : Job} {F : Frame d} {u : F.Names} {P Q : Rows} {r s : Row} {n : Int}

variable {R W : List Pip} {I : List Nat} {K : List Stamp} {A B C : Pip}
  {h : Bool} {s₀ : Ink} {G H : Panel}

structure Move where
  peak : Bool
  ink : Ink
  turn : Nat
  deriving Repr, Inhabited

structure Program where
  col : Col
  sign : Bool
  ink : Ink
  steps : List Move
  deriving Repr, Inhabited

namespace Panel
def attach (d : Job) (p : Bool) (s : Ink) (W : List Pip) (I : List Nat) (K : List Stamp) :
    Option Panel :=
  match W with
  | A::C::R =>
    let h := C.col == pred A.col
    if C.col = nextCol (!h) A.col then
      if p then some (up d A C R I K h s)
      else match R with
      | [] => none
      | B::L =>
        if B.col = nextCol h A.col ∧ C.power = -load d h C.col s then
          some (down d A C B L I K h s)
        else none
    else none
  | _ => none

def play (d : Job) (G : Panel) : List Move -> Option Panel
  | [] => some G
  | step::M => match attach d step.peak step.ink G.rim G.core G.bills with
    | none => none
    | some V => play d {V with rim := pivot step.turn V.rim} M

theorem attach_built {p : Bool} (g : Built d G)
    (t : attach d p s₀ G.rim G.core G.bills = some H) : Built d H := by
  obtain ⟨_|⟨a,_|⟨c,R⟩⟩,i,k⟩ := G <;> try contradiction
  simp only [attach] at t
  split at t
  next y =>
    split at t
    next => obtain rfl := Option.some.inj t; exact g.up y s₀
    next =>
      cases R with
      | nil => contradiction
      | cons b L =>
        simp only at t
        split at t
        next u => obtain rfl := Option.some.inj t; exact g.down y u.1 u.2
        · contradiction
  · contradiction

theorem play_built {M : List Move} (g : Built d G) (t : play d G M = some H) : Built d H := by
  induction M generalizing G with
  | nil => obtain rfl := Option.some.inj t;exact g
  | cons z M ih =>
    rw [play] at t
    split at t
    · contradiction
    next u => exact ih ((attach_built g u).move _) t
end Panel

def Program.run (d : Job) (P : Program) :=
  Panel.play d (Panel.initial d P.col P.sign P.ink) P.steps

theorem Program.built {p : Program} (h : p.run d=some G) : G.Built d :=
  Panel.play_built (Panel.seed d p.col p.sign p.ink) h

end Crown.Frame
