import Crown.Sweep
/-! Every allowable block must have an entry. The expensive circuit
test may start at a best ranked boundary. -/
namespace Crown.Frame
open List Col
open Class12 (D Row Rows Paint par par_perm Integral Exact roll roll_perm
  Motion Rotates Rotations on_set injective_on map_extends nodup_cons_parts
  row_sub allperm par_point par_map par_xor par_agree)
variable {d : Job} {F : Frame d} {u : F.Names} {P Q : Rows} {r s : Row} {n : Int}

namespace One
open Net (hit)


def Place.required (p : Place) :=
  !p.slot.mark &&
    !((p.slot.prior == .one .o && p.slot.after == same p.i) ||
      (p.slot.after == .one .o && p.slot.prior == same p.i))

def Place.rank (p : Place) :=
  if p.required then surname p.i p.w % 10000000000000000 else 10000000000000000

def Place.chosen (p : Place) :=
  let r := p.rank
  (walk Place.next p p.w.length).all (fun q => !q.required || decide (r ≤ q.rank))

def smallAt (B : Book) (m : Catalog) (L : Bans) (p : Place) : Bool :=
  p.slot.mark || (covered B (p.moves m L) && (!p.chosen || circuits B m L p))

def shortCheck (B : Book) (L : Bans) (i : Col) (h : Bool) (n : Nat) :=
  let m := catalog .C1
  (shortStars .C1 i h n).all (fun w => smallAt B m L ⟨i,h,w⟩)

def smallCheck (B : Book) (L : Bans) (i : Col) (h : Bool) :=
  [6,8,10].all (shortCheck B L i h)

def allSmall (B : Book) (L : Bans) :=
  colors.all fun i => signs.all (smallCheck B L i)

theorem checked_short {B : Book} {L : Bans} {p : Place} (t : allSmall B L)
    (m : p.w.length ∈ [6,8,10]) (s : p.w ∈ shortStars .C1 p.i p.h p.w.length)
    (v : ¬p.slot.mark) : covered B (p.moves (catalog .C1) L) ∧
      (p.chosen -> circuits B (catalog .C1) L p) := by
  simp only [allSmall,smallCheck,shortCheck,all_eq_true] at t
  have w : smallAt B (catalog .C1) L p :=
    t p.i (in_colors _) p.h (in_signs _) _ m _ s
  simp only [smallAt,Bool.or_eq_true,Bool.and_eq_true] at w
  have k := w.resolve_left v
  exact ⟨k.1,fun y => k.2.resolve_left (by simp [y])⟩
end One
end Crown.Frame
