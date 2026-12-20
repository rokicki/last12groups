import Five.LongCuts

/-! Taking the smaller centered entry in each list preserves
the alternating sum. Both entries affected by a flip change by
the same amount. -/
namespace Crown.Frame.Sight
open List Col
variable {α : Type} {u v : Nat} {c : Col} {s t : Tone}

open Class12 (roll)


def least (i : Col) (h : Bool) (s : Tone) :=
  signed h (min (entry .C5 s.first i) (entry .C5 s.last i))

def correction (i : Col) (h : Bool) (u v : Ink) :=
  least i h (twin u (mate i v)) - load .C5 h i u

theorem correct_other (i : Col) (h : Bool) (u v : Ink) :
    least i h (twin u (mate i v)) = load .C5 h i u - correction i (!h) v u := by
  cases i <;> cases h <;> cases u <;> cases v <;> decide

theorem baseline_dye (i : Col) (t : Tone) :
    baseline .x (dye (inv i) t) = min (entry .C5 t.first i) (entry .C5 t.last i) - 1 := by
  cases t with
  | one a => cases i <;> cases a <;> decide
  | two a b => cases i <;> cases a <;> cases b <;> decide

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


def tokenAt (T : Net five) (a : Ray) : Glyph :=
  ⟨a.2,dye (inv (T.base a)) (T.offer a),(T.viewEnd (T.base a) true a.rev).star⟩

def tokens (T : Net five) (a : Ray) := (T.ring a).map T.tokenAt

def discount (T : Net five) (a : Ray) :=
  if T.val a.rev=4 then correction (T.base a) a.2 (T.ink a) (T.ink a.rev) else 0

theorem least_step (ha : T.ok a) (e : T.val a≠4) :
    least (T.base a) a.2 (T.offer a) =
      T.discount a - T.discount (T.spin a) - T.jumpR a := by
  have y : load .C5 a.2 (T.base a) (T.ink a) = -T.jumpR a := load_way _ _ _ _
  by_cases f : T.val a.rev=4
  · have q : T.val (T.spin a).rev ≠ 4 :=
      fun h => one_small ha.side h ((congrArg deg (next_vertex ha)).trans f)
    rw [offer_there ha f,discount,discount,ite_eq_left f,ite_eq_right q,correction];omega
  rw [discount,discount,ite_eq_right f]
  by_cases b : T.val (T.spin a).rev=4
  · rw [ite_eq_left b,offer_ahead ha b,across_ink ha,spin_base ha,spin_snd,correct_other];omega
  · have h : T.plain a := ⟨⟨e,f⟩,b⟩
    rw [ite_eq_right b,offer_plain h,least,Tone.first,Tone.last,Int.min_self]
    unfold load at y;omega

def parityUnit (a : Ray) := signed a.2 1

theorem token_step (ha : T.ok a) (e : T.val a≠4) :
    (T.tokenAt a).step = T.discount a - T.discount (T.spin a) - T.jumpR a - parityUnit a := by
  rw [← least_step ha e,Glyph.step,tokenAt,baseline_dye,least,parityUnit]
  cases a.2 <;> simp [signed] <;> omega

theorem unit_sum (ha : T.ok a) : ((T.ring a).map parityUnit).sum = 0 := by
  have p : ((T.ring a).map T.spin).Perm (T.ring a) := by rw [closes ha];exact roll_perm _
  have k := sum_eq (p.map parityUnit)
  have e : (T.ring a).map (parityUnit ∘ T.spin) =
      (T.ring a).map (fun b => 0-parityUnit b) :=
    map_inj_left.mpr fun b _ => by simp [parityUnit,Sight.opposite]
  rw [map_map,e,sum_minus] at k
  have q (l : List Ray) : (l.map (fun _ => (0:Int))).sum=0 := by induction l <;> simp_all
  rw [q] at k
  omega

theorem token_balance (ha : T.ok a) (e : T.val a≠4) (l : T.val a < 26) :
    ((T.tokens a).map Glyph.step).sum = 0 := by
  have h : (T.ring a).map (fun b => T.discount (T.spin b)) =
      ((T.ring a).map T.spin).map T.discount := by rw [map_map];rfl
  have p : ((T.ring a).map T.spin).Perm (T.ring a) := by rw [closes ha];exact roll_perm _
  have y : (T.tokens a).map Glyph.step = (T.ring a).map (fun b =>
      T.discount b - T.discount (T.spin b) - T.jumpR b - parityUnit b) := by
    rw [tokens,map_map]
    exact map_inj_left.mpr fun b u => token_step (on_ring ha u).1
      (by rw [val,(on_ring ha u).2];exact e)
  rw [y,sum_minus,sum_minus,sum_minus,h,sum_eq (p.map _),unit_sum ha,
    ha.balance (by exact l)]
  omega

end


end Net
end Crown.Frame
