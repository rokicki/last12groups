import Five.Reports

/-! Each triangle has three corner prices, and a selected
edge has two ends and two opposite corners. -/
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
variable {A : Layout T C} {p u : Pin} {o : Parcel}


variable {S : Stock} {P : Fees} {f : Bool} {x : Clip}

def angleCost (T : Net five) (C : Registry) (P : Fees) (a : Ray) :=
  P.bend (T.elbow C a)

def tipCost (T : Net five) (C : Registry) (P : Fees) (a : Ray) :=
  if T.val a ≤ 6 then P.tipFee (T.elbow C a) else 0

def bandCost (T : Net five) (C : Registry) (P : Fees) (a : Ray) :=
  P.triple (T.ticket C.D (T.prev a)) (T.ticket C.D a) (T.ticket C.D (T.spin a))

theorem elbow_formula (t : T.Ready C) (ha : T.ok a) :
    T.elbow C a = if a.2 then (T.number C.D (T.side a),T.number C.D a)
      else (T.number C.D a,T.number C.D (T.side a)) := by
  simp only [elbow,knot,t.coded.signs ha,side,ticket_abs,number_rev]
  cases a.2 <;> rfl

theorem Covers.triangle (s : Covers A S) (t : T.Ready C)
    (q : faceTest P (corners P S)) (ha : T.ok a) :
    0 ≤ T.byFace (T.angleCost C P) a := by
  have f := s.possible t P ha
  have g := s.possible t P ha.side
  have l := s.possible t P ha.side.side
  simp only [byFace,angleCost,rimRay,elbow_formula t ha,elbow_formula t ha.side,
    elbow_formula t ha.side.side,side_snd,third ha] at f g l ⊢
  cases e : a.2 <;> simp [e] at f g l ⊢
  · have := face_safe q f g l;omega
  · exact face_safe q f l g

theorem flank_pos (t : T.Ready C) (ha : T.ok a) (e : a.2=true)
    (u : (decode C.D (T.number C.D a)).flanks) :
    T.val (T.side a) = 4 ∧ T.val (T.side a.rev) = 4 := by
  obtain ⟨dir,h⟩ := id_facing ha
  rw [t.coded.decode ha,h,oriented,ite_eq_left e] at u
  simp only [Sight.Edge.flanks,edgeView,viewEnd_four,Bool.and_eq_true,beq_iff_eq] at u
  have f : T.val (T.prev a).rev = 4 ∧ T.val (T.spin a).rev = 4 := by
    cases dir
    · exact u.symm
    · exact u
  refine ⟨f.2,?_⟩
  rw [← spin_val ha.rev.side,← rev_side]
  exact f.1

theorem elbow_side (t : T.Ready C) (ha : T.ok a) :
    T.elbow C (T.side a) = if a.2 then (T.number C.D (T.prev a.rev),T.number C.D (T.spin a))
      else (T.number C.D (T.spin a),T.number C.D (T.prev a.rev)) := by
  rw [elbow_formula t ha.side,side_snd,prev,Ray.rev_rev]
  simp only [rimRay,side,number_rev]

theorem Covers.band (s : Covers A S) (t : T.Ready C)
    (q : bandTest C.D P (corners P S) (bandSlots P S)) (ha : T.ok a) (e : a.2=true)
    (u : T.number C.D a ∈ P.focus) :
    0 ≤ T.bandCost C P a + T.bandCost C P a.rev +
      T.tipCost C P (T.side a.rev) + T.tipCost C P (T.side a) := by
  obtain ⟨b,f⟩ := flank_pos t ha e (flanks q u)
  have y := s.angle (P:=P) t ha.side (.inl (by omega))
  have z := s.angle (P:=P) t ha.rev.side (.inl (by omega))
  have l := s.pocket (P:=P) t ha (by simp [Fees.marked,Std.HashSet.contains_iff_mem,u])
  have r := s.pocket (P:=P) t ha.rev (by simp [Fees.marked,Std.HashSet.contains_iff_mem,u])
  have w : T.ticket C.D a = (T.number C.D a : Int) := by rw [ticket,signed,e];rfl
  simp only [Net.pocket,slotEntry,ticket_abs,ticket_rev,w,bandCost,Fees.triple,tipCost,b,f,
    elbow_side t ha,elbow_side t ha.rev,Ray.rev_rev,Ray.rev_snd,e,Bool.not_true,
    show 4 ≤ 6 by decide,↓reduceIte] at y z l r ⊢
  rw [pairKey,Nat.min_comm (T.number C.D (T.prev a.rev)),Nat.max_comm (T.number C.D (T.prev a.rev))] at r
  have v := band_safe q u l (u:=T.number C.D (T.spin a.rev)) (v:=T.number C.D (T.prev a.rev)) r z y
  rw [show pairKey (T.number C.D (T.spin a.rev)) (T.number C.D (T.prev a.rev)) =
    pairKey (T.number C.D (T.prev a.rev)) (T.number C.D (T.spin a.rev)) by
      rw [pairKey,pairKey,Nat.min_comm,Nat.max_comm]] at v
  exact v

end


end Net
end Crown.Frame
