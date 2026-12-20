import Crown.Original

/-! Boundary data at a visit to a vertex. Load is the signed sum
over this sector. The name is allowed to recur. -/
namespace Crown.Frame
open List Col
open Class12 (D Row Rows Paint par par_perm Integral Exact roll roll_perm
  Motion Rotates Rotations on_set injective_on map_extends nodup_cons_parts
  row_sub allperm par_point par_map par_xor par_agree)
variable {d : Job} {F : Frame d} {u : F.Names} {P Q : Rows} {r s : Row} {n : Int}

structure Port where
  col : Col
  tag : Row
  power : Int
  deriving DecidableEq, Repr

def Port.add (A : Port) (n : Int) : Port := ⟨A.col,A.tag,A.power+n⟩

open Tile Loop
variable {S U : Site F} {a b c e : Ray} {L M N : Loop} {K : Loops}
variable {R W : List Port} {A B C : Port} {t : Tile} {J : List Tile} {m : Int}

namespace Site
def Fits (S : Site F) (A : Port) (a : Ray) :=
  S.col a = A.col ∧ S.tag a = A.tag

def Span (S : Site F) (a : Ray) : List Port -> Loop -> Ray -> Int -> Prop
  | [],[],b,n => S.Join a b n
  | A::R,c::L,b,n => S.Fits A c ∧ S.Join a c A.power ∧ S.Span c R L b n
  | _,_,_,_ => False

def Rim (S : Site F) : List Port -> Loop -> Prop
  | A::R,a::L => S.Fits A a ∧ S.Span a R L a A.power
  | _,_ => False

@[simp] theorem span_nil : S.Span a [] [] b n ↔ S.Join a b n := Iff.rfl
@[simp] theorem span_cons : S.Span a (A::R) (c::L) b n ↔
    S.Fits A c ∧ S.Join a c A.power ∧ S.Span c R L b n := Iff.rfl
@[simp] theorem rim_cons : S.Rim (A::R) (a::L) ↔
    S.Fits A a ∧ S.Span a R L a A.power := Iff.rfl

theorem Span.length (h : S.Span a R L b n) : R.length = L.length := by
  induction R generalizing L a with
  | nil => cases L <;> first | rfl | exact False.elim h
  | cons A R ih =>
    cases L with
    | nil => exact False.elim h
    | cons i L => exact congrArg Nat.succ (ih h.2.2)

theorem Rim.length (h : S.Rim R L) : R.length = L.length := by
  cases R <;> cases L <;> first | exact False.elim h | exact congrArg Nat.succ h.2.length

theorem span_app (g : R.length = L.length) :
    S.Span a (R ++ A::W) (L ++ c::M) b n ↔
      S.Span a R L c A.power ∧ S.Fits A c ∧ S.Span c W M b n := by
  induction R generalizing a L with
  | nil =>
    cases L <;> simp at g
    simp [and_left_comm]
  | cons A R ih =>
    cases L with
    | nil => simp at g
    | cons r L =>
      have z := Nat.succ.inj g
      simp only [cons_append,span_cons,ih z,and_assoc]

theorem Rim.turn (g : R.length = L.length) (h : S.Rim (R++W) (L++M)) :
    S.Rim (W++R) (M++L) := by
  have z := h.length
  rw [length_append,length_append] at z
  have j : W.length = M.length := by omega
  cases R with
  | nil =>
    have t : L=[] := length_eq_zero_iff.mp g.symm
    simpa [t] using h
  | cons A R =>
    cases W with
    | nil =>
      have t : M=[] := length_eq_zero_iff.mp j.symm
      simpa [t] using h
    | cons B W =>
      cases L with
      | nil => simp at g
      | cons a L =>
        cases M with
        | nil => simp at j
        | cons b M =>
          rw [cons_append,cons_append,rim_cons,span_app (Nat.succ.inj g)] at h
          rw [cons_append,cons_append,rim_cons,span_app (Nat.succ.inj j)]
          exact ⟨h.2.2.1,h.2.2.2,h.1,h.2.1⟩

theorem Span.more (h : S.Span a R L b n) (k : S.Join b.rev c m) :
    S.Span a R L c (n+m) := by
  induction R generalizing a L with
  | nil =>
    cases L with
    | nil => exact S.join_extend h k
    | cons => exact False.elim h
  | cons A R ih =>
    cases L with
    | nil => exact False.elim h
    | cons => exact ⟨h.1,h.2.1,ih h.2.2⟩

theorem Span.less (h : S.Span a R L b (n+m)) (k : S.Join c.rev b m) :
    S.Span a R L c n := by
  have t := S.join_rev k
  rw [Ray.rev_rev] at t
  have y := h.more t
  rwa [Int.add_neg_cancel_right] at y

end Site
end Crown.Frame
