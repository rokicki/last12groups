import Five.Posts

/-! Anchor a partial high neighborhood at a specified spoke.
All the colors and the choice of sense can be recovered for use
by the overlap test. -/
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
variable {r s : Post} {d : Bool} {m n : Charge}

def HighPost (T : Net five) (C : Registry) (a : Ray) (j k : Nat) :=
  T.ok a ∧ (j≠0 → ∃ d, (phase (C.M.get (j-1)) k).w=T.viewStar (T.base a) d a)

theorem Ride.high_post (r : T.Ride C v j) (k : Nat) :
    T.HighPost C (T.positioned v k) j (if j=0 then 0 else k) := by
  refine ⟨r.ok.pace _ _,fun h => ⟨v.2,?_⟩⟩
  rw [ite_eq_right h,(r.mid h).2.1,phase_of r.ok r.pos];rfl

theorem HighPost.clear (g : T.HighPost C a j k) (t : T.Ready C)
    (h : T.Posted C a.rev r) :
    highClash C j k a.2 (T.naked C a) r.idAt = false := by
  rw [highClash]
  split
  · rfl
  next e =>
    obtain ⟨s,b⟩ := g.2 e
    obtain ⟨d,l⟩ := h.pin t
    obtain ⟨f,u⟩ := compact_front t g.1 s
    have q := partial_rose g.1 s
    have z := congrArg Key.q u
    change (frontEdge C.D (16*(T.naked C a).natAbs) a.2 f).q =
      dye (inv (T.base a)) (T.viewTone s a) at z
    apply Bool.eq_false_iff.mpr
    intro h0
    have x := all_eq_true.mp h0 _ (in_signs f)
    simp only [b,partial_key u,view_now g.1,z,↓reduceIte] at x
    split at x
    next m => rw [together g.1 m q l.rose] at x;contradiction
    next m =>
      have y := together g.1.rev (by simp [m]) l.rose (d:=s)
        (q:=partialView (T.viewStar (T.base a) s a) (T.edgeView (T.base a) s a))
        (by rw [Ray.rev_rev];exact q)
      rw [y] at x;contradiction

def Used (T : Net five) (C : Registry) (a : Ray) : Sight.Origin → Prop
  | .low p => T.Posted C a p
  | .high j k => T.HighPost C a j k

def Correct (T : Net five) (C : Registry) (a : Ray) (m : Charge) :=
  m.code=T.naked C a ∧ T.Used C a m.place

theorem Correct.agree (x : T.Correct C a m) (y : T.Correct C a.rev n) (t : T.Ready C)
    (e : a.2=true) : mismatch C (rejected C) m n = false := by
  obtain ⟨s,h⟩ := x
  obtain ⟨d,r⟩ := y
  unfold mismatch
  rw [s,d]
  cases i : m.place <;> cases j : n.place <;> rw [i] at h <;> rw [j] at r
  · exact Posted.agree h r t
  · have v := HighPost.clear r t (by rw [Ray.rev_rev];exact h)
    rw [Ray.rev_snd,e] at v;exact v
  · have v := HighPost.clear h t r
    rw [e] at v;exact v
end


end Net
end Crown.Frame
