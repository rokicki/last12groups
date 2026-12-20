import Crown.Atom
/-! The sum of the two displayed entries on each face, divided by two,
gives the same signed sum as any reading. Endpoint corrections telescope. -/
namespace Crown.Frame
open List Col
open Class12 (D Row Rows Paint par par_perm Integral Exact roll roll_perm
  Motion Rotates Rotations on_set injective_on map_extends nodup_cons_parts
  row_sub allperm par_point par_map par_xor par_agree)
variable {d : Job} {F : Frame d} {u : F.Names} {P Q : Rows} {r s : Row} {n : Int}

theorem add_twin (d : Job) (c : Col) (b : Bool) (u v : Ink) :
    load d b c (twin u v).first + load d b c (twin u v).last =
    load d b c u + load d b c v := by
  rw [twin];split
  · rfl
  · exact Int.add_comm _ _

theorem load_difference (d : Job) (c : Col) (b : Bool) (u v : Ink) :
    load d (!b) c (mate c u) - load d (!b) c v =
    load d b c u - load d b c (mate c v) := by
  have h := mate_sum d c u
  have g := mate_sum d c v
  cases b <;> simp [load,signed] <;> omega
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

def adjustAt (T : Net F) (a : Ray) :=
  if T.val a.rev=4 then load d a.2 (T.base a) (mate (T.base a) (T.ink a.rev)) - T.debit a
  else 0

theorem average_step (ha : T.ok a) (v : T.val a≠4) :
    Atom.weight d (T.base a) (T.atom a) =
      T.adjustAt a - T.adjustAt (T.spin a) - (T.jumpR a + T.jumpR a) := by
  have e : T.debit a = -T.jumpR a := load_way _ _ _ _
  by_cases x : T.val a.rev=4
  · have q : T.val (T.spin a).rev ≠ 4 :=
      fun h => one_small ha.side h ((congrArg deg (next_vertex ha)).trans x)
    simp only [Atom.weight,atom,offer_there ha x,add_twin,adjustAt,ite_eq_left x,
      ite_eq_right q,Int.sub_zero]
    unfold debit at *
    omega
  by_cases y : T.val (T.spin a).rev=4
  · simp only [Atom.weight,atom,offer_ahead ha y,add_twin,adjustAt,ite_eq_right x,
      ite_eq_left y,across_ink ha,debit,spin_base ha,spin_snd,load_difference]
    unfold debit at e
    omega
  have k : T.plain a := ⟨⟨v,x⟩,y⟩
  simp only [Atom.weight,atom,offer_plain k,Tone.first,Tone.last,adjustAt,ite_eq_right x,
    ite_eq_right y]
  unfold debit at e
  omega

theorem avg_balance (ha : T.ok a) (v : T.val a≠4)
    (l : T.val a < if d=.C1 then 92 else 26) :
    ((T.chain a).map (Atom.weight d (T.base a))).sum=0 := by
  have h : (T.ring a).map (fun b => T.adjustAt (T.spin b)) =
      ((T.ring a).map T.spin).map T.adjustAt := by rw [map_map];rfl
  have p : ((T.ring a).map T.spin).Perm (T.ring a) := by rw [closes ha];exact roll_perm _
  have y : (T.chain a).map (Atom.weight d (T.base a)) = (T.ring a).map
      (fun b => T.adjustAt b - T.adjustAt (T.spin b) - (T.jumpR b + T.jumpR b)) := by
    rw [chain,map_map]
    apply map_congr_left
    intro b k
    obtain ⟨hb,e⟩ := on_ring ha k
    rw [Function.comp_apply,<-same_origin hb ha e,average_step hb (by rw [val,e];exact v)]
  rw [y,sum_minus,sum_minus,h,sum_eq (p.map _),sum_plus,ha.balance l]
  omega
end


end Net
end Crown.Frame
