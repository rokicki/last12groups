import Crown.Book
/-! Finite test over oriented plain triangles, without quotienting by
color or direction. -/
namespace Crown.Frame
open List Col
open Class12 (D Row Rows Paint par par_perm Integral Exact roll roll_perm
  Motion Rotates Rotations on_set injective_on map_extends nodup_cons_parts
  row_sub allperm par_point par_map par_xor par_agree)
variable {d : Job} {F : Frame d} {u : F.Names} {P Q : Rows} {r s : Row} {n : Int}

namespace One
open Net (hit)

variable {B : Book} {q : Corner}

def highFee : Int := 76883584
def six (a : Int) : Int := if a>0 then 1 else 0

def Corner.specialFrame (q : Corner) : Bool :=
  q.ink == .o && q.far == same q.i &&
    q.after == same (nextCol q.h q.i) && q.before == same (nextCol (!q.h) q.i)

def hot (x y z : Int) :=
  (x == rectangleID && y == rectangleID && (z == rectangleID || z == -1)) ||
  (x == rectangleID && y == -1 && z == rectangleID) ||
  (x == -1 && y == rectangleID && z == rectangleID)

def Corner.central (q : Corner) := q.specialFrame && hot q.a q.b q.c
def Corner.credit (B : Book) (q : Corner) : Int := B.single q + B.single q.rotate + B.single q.rotate.rotate

def allowed (i : Col) (s : Ink) := (palette i).filter (fun t => !t.has s)
def selfValues (B : Book) (i : Col) (h : Bool) (s : Ink) (x y : Tone) : List Int :=
  B.possible ⟨i,h,s,default,x,y,0,0,0⟩

def Corner.cap (q : Corner) :=
  triangleTest q.i q.h (.one q.ink) q.far q.after q.before (six q.a + six q.b + six q.c)

def Corner.check (B : Book) (q : Corner) : Bool :=
  if B.sees q && B.sees q.rotate && B.sees q.rotate.rotate && q.cap then
    if q.central then q.a != -1 || decide (highFee ≤ B.single q)
    else decide (0 ≤ q.credit B)
  else true

def plainChecks (B : Book) (i : Col) (h : Bool) : Bool :=
  let j := nextCol h i
  let k := nextCol (!h) i
  inks.all (fun s =>
    (allowed j s).all (fun y =>
    (allowed k s).all (fun x =>
    (allowed i s).all (fun z =>
    (selfValues B i h s x y).all (fun a =>
    (selfValues B j h s z x).all (fun b =>
    (selfValues B k h s y z).all (fun c =>
      Corner.check B ⟨i,h,s,z,x,y,a,b,c⟩)))))))

def allPlains (B : Book) := colors.all (fun i => signs.all (plainChecks B i))

theorem Corner.roll3 (q : Corner) : q.rotate.rotate.rotate=q := by
  simp [Corner.rotate]
  cases q;cases ‹Bool› <;> cases ‹Col› <;> rfl

theorem Corner.central_turn (q : Corner) : q.rotate.central=q.central := by
  simp only [central,specialFrame,Corner.rotate,next_next,next_back]
  unfold hot
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,Bool.or_eq_true]
  grind

theorem possible_of (h : B.sees q) :
    q.a ∈ selfValues B q.i q.h q.ink q.before q.after := by
  rw [Book.sees,Bool.and_eq_true] at h
  exact contains_iff_mem.mp h.2

attribute [local irreducible] Book.sees Book.single Book.possible Book.query
  Corner.localID Corner.key Corner.check selfValues
set_option maxHeartbeats 90000 in
theorem plain_checked (t : allPlains B)
    (e : B.sees q) (f : B.sees q.rotate) (g : B.sees q.rotate.rotate)
    (x : q.before ∈ allowed (nextCol (!q.h) q.i) q.ink)
    (y : q.after ∈ allowed (nextCol q.h q.i) q.ink)
    (z : q.far ∈ allowed q.i q.ink) (a : q.cap) :
    (q.central -> q.a= -1 -> highFee ≤ B.single q) ∧
    (¬q.central -> 0 ≤ q.credit B) := by
  simp only [allPlains,plainChecks,all_eq_true] at t
  have u := t _ (in_colors q.i) _ (in_signs q.h) _ (in_inks q.ink) _ y _ x _ z
  have b := possible_of f
  simp only [Corner.rotate] at b
  have v := possible_of g
  simp only [Corner.rotate,next_next] at v
  have w : q.check B := u q.a (possible_of e) q.b b q.c v
  simp only [Corner.check,e,f,g,a,Bool.and_self,↓reduceIte] at w
  split at w
  next h =>
    simp only [Bool.or_eq_true,bne_iff_ne,decide_eq_true_eq] at w
    exact ⟨fun _ k => w.resolve_left (fun h => h k),fun u => False.elim (u h)⟩
  next h => exact ⟨fun u => False.elim (h u),fun _ => of_decide_eq_true w⟩
end One
end Crown.Frame
