import Crown.Compatible
/-! Class 1 records and the displacement tag. The star of a high
neighbor is omitted, but its tag remains fixed as the anchor moves. -/
namespace Crown.Frame
open List Col
open Class12 (D Row Rows Paint par par_perm Integral Exact roll roll_perm
  Motion Rotates Rotations on_set injective_on map_extends nodup_cons_parts
  row_sub allperm par_point par_map par_xor par_agree)
variable {d : Job} {F : Frame d} {u : F.Names} {P Q : Rows} {r s : Row} {n : Int}

namespace One
open Net (hit)

def symbol (i : Col) := mate i .o
def same (i : Col) := twin (symbol i) (symbol i)

def unit (i : Col) (s : Ink) : Int :=
  if s = .o then -1 else if s=symbol i then 1 else 0

def vector (i : Col) (s : Dot) := unit i s.tone.first + unit i s.tone.last

def drift (i : Col) : Star -> Int
  | [] => 0
  | s::w => vector i s - drift i w

def role (i : Col) (w : Star) : Int :=
  if w.length ≤ 6 then 1 else
  if w.length ≤ 10 then (if drift i w=0 then 0 else -1)
  else -3

def cutStar (w : Star) : Star := if w.length ≤ 6 then w else []

structure Guest where
  fan : Star
  tag : Int
  deriving DecidableEq, Hashable, Inhabited, Repr

def host (i : Col) (w : Star) : Guest := ⟨cutStar w,role i w⟩
def Guest.next (g : Guest) : Guest := ⟨roll g.fan,g.tag⟩
def Guest.prev (g : Guest) : Guest := ⟨unroll g.fan,g.tag⟩
def high (t : Int) : Guest := ⟨[],t⟩
def highs : List Guest := [high 0,high (-1),high (-3)]
def visitTypes (w : Star) : List Guest :=
  if w.isEmpty then highs else [⟨w,1⟩]

def guests (m : Catalog) (s : Socket) := (neighbors m s).flatMap visitTypes

def sectionSum (h : Bool) (i : Col) : Star -> Int
  | [] => 0
  | s::w => signed h (vector i s) + sectionSum (!h) i w

theorem tag_drift (i : Col) (w : Star) (h : Bool) : sectionSum h i w = signed h (drift i w) := by
  induction w generalizing h with
  | nil => cases h <;> rfl
  | cons s w ih =>
    rw [sectionSum,drift,ih]
    cases h <;> simp [signed] <;> omega
end One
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

open Crown.Frame.One

def guest (T : Net F) (a : Ray) := host (T.base a) (T.star a)
def tax (T : Net F) (a : Ray) := signed a.2 (vector (T.base a) (T.dot a))

theorem tag_walk (ha : T.ok a) (m : Nat) :
    sectionSum a.2 (T.base a) ((walk T.spin a m).map T.dot) =
      ((walk T.spin a m).map T.tax).sum := by
  induction m generalizing a with
  | zero => rfl
  | succ m ih =>
    rw [walk,map_cons,sectionSum,map_cons,sum_cons,<-ih ha.spin,spin_base ha,spin_snd]; rfl

theorem tag_origin (ha : T.ok a) (hb : T.ok b) (y : T.home b=T.home a) :
    role (T.base b) (T.star b) = role (T.base a) (T.star a) := by
  have k := hb.read.1
  rw [y] at k
  have r := sum_eq ((k.trans ha.read.1.symm).map T.tax)
  rw [ring,ring,<-tag_walk ha,<-tag_walk hb,tag_drift,tag_drift] at r
  have t : drift (T.base b) (T.star b)=0 ↔ drift (T.base a) (T.star a)=0 := by
    unfold star ring
    cases h : a.2 <;> cases j : b.2 <;> simp [h,j,signed] at r <;> omega
  simp only [role,t,star_len,val,y]

theorem guest_fan (T : Net F) (a : Ray) : (T.guest a).fan=T.thin a := by
  simp only [guest,host,cutStar,star_len,thin]

theorem guest_turn (ha : T.ok a) : T.guest (T.spin a)=(T.guest a).next := by
  unfold guest host Guest.next
  simp only [tag_origin ha ha.spin (spin_home ha)]
  rw [spin_star ha]
  simp only [cutStar,roll_len]
  split <;> rfl

theorem guest_prev (ha : T.ok a) : T.guest (T.prev a)=(T.guest a).prev := by
  unfold guest host Guest.prev
  simp only [tag_origin ha ha.prev (prev_home ha)]
  rw [prev_star ha]
  simp only [cutStar,unroll_len]
  split <;> rfl

theorem guest_out (ha : T.ok a) : T.guest a ∈ visitTypes (T.thin a) := by
  have k := ha.size
  simp only [guest,host,cutStar,role,star_len,visitTypes,thin]
  by_cases v : T.val a ≤ 6
  · have g : (T.star a).isEmpty=false := by
      rw [Bool.eq_false_iff,ne_eq,List.isEmpty_iff_length_eq_zero,star_len];omega
    simp [v,g]
  · simp only [ite_eq_right v,isEmpty_nil,↓reduceIte,highs,high]
    split
    next => split <;> simp
    · simp

theorem guest_available (ha : T.ok a) :
    T.guest a.rev ∈ guests (catalog d) (T.sock a) :=
  mem_flatMap.mpr ⟨_,thin_choice ha,guest_out ha.rev⟩
end


end Net
end Crown.Frame
