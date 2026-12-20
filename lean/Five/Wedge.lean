import Five.GroupList

/-! Universal positions for each wedge of a group. The first
spoke of each rim pair comes from a six and the second from a four. -/
namespace Crown.Frame.Sight
open List Col
variable {α : Type} {u v : Nat} {c : Col} {s t : Tone}

open Class12 (roll)


abbrev Coupling := Pin × Pin
def ties (i j e : Nat) : List Coupling :=
  [((i,0),(j,1)),((i,5),(e,2)),((j,2),(e,3))]
def ends (i j e : Nat) : List Coupling :=
  [((i,4),(e,1)),((j,3),(e,0))]
def wedges (n : Nat) (f : Nat → Nat → Nat → List Coupling) :=
  if n=3 then f 0 1 2 else if n=6 then f 0 1 3 ++ f 1 2 4 ++ f 2 0 5 else []
def joins (n : Nat) := wedges n ties
def rims (n : Nat) := wedges n ends
def inside (n : Nat) (p : Pin) := (joins n).any fun j => j.1==p || j.2==p

end Crown.Frame.Sight

namespace Crown.Frame
open List Col
open Class12 (D Row Rows Paint par par_perm Integral Exact roll roll_perm
  Motion Rotates Rotations on_set injective_on map_extends nodup_cons_parts
  row_sub allperm par_point par_map par_xor par_agree)
variable {r s : Row}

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


variable {p : Pin} {s0 : Coupling} {x0 y0 z0 : Nat}

def pointed (T : Net five) (l : List Reader) (p : Pin) :=
  T.positioned (peek l p.1) p.2

def Fits (T : Net five) (l : List Reader) (p : Pin) : Prop :=
  p.1 < l.length ∧ p.2 < T.val (peek l p.1).1

def Tied (T : Net five) (l : List Reader) (s : Coupling) : Prop :=
  T.Fits l s.1 ∧ T.Fits l s.2 ∧ T.pointed l s.2 = (T.pointed l s.1).rev

def EndsAt (T : Net five) (l : List Reader) (s : Coupling) : Prop :=
  T.Fits l s.1 ∧ T.Fits l s.2 ∧
    T.val (T.pointed l s.1) = 6 ∧ T.val (T.pointed l s.2) = 4 ∧
    (T.spin (T.pointed l s.1).rev = (T.pointed l s.2).rev ∨
     T.spin (T.pointed l s.2).rev = (T.pointed l s.1).rev)

def AlignedAt (T : Net five) (l : List Reader) (i j e : Nat) : Prop :=
  (∀ s ∈ ties i j e, T.Tied l s) ∧ (∀ s ∈ ends i j e, T.EndsAt l s)

theorem across_rim (ha : T.ok a) (h : c=a.rev) (dir : Bool) :
    T.spin (T.sweep dir a).rev = (T.sweep (!dir) c).rev ∨
    T.spin (T.sweep (!dir) c).rev = (T.sweep dir a).rev := by
  subst c
  cases dir
  · right;simpa only [Ray.rev_rev,sweep,Bool.not_false,Bool.not_true,Bool.false_eq_true,↓reduceIte]
      using over_flank ha.rev true
  · exact Or.inl (over_flank ha true)

theorem pack_rim (p : T.Rect5 sense a) (q : T.SmallE (!sense) b) {j k : Nat}
    (hx : x0 < l.length) (hz : z0 < l.length)
    (u : peek l x0 = (a,sense)) (v : peek l z0 = (b,!sense))
    (hj : j<6) (hk : k<4)
    (h : T.spin (T.pace sense a j).rev = (T.pace (!sense) b k).rev ∨
         T.spin (T.pace (!sense) b k).rev = (T.pace sense a j).rev) :
    T.EndsAt l ((x0,j),(z0,k)) := by
  simp only [EndsAt,Fits,pointed,positioned,u,v,pace_val p.1,pace_val q.1,rect_six p,
    little_four q]
  exact ⟨⟨hx,hj⟩,⟨hz,hk⟩,trivial,trivial,h⟩

theorem in_wedge (p : T.Rect5 sense a) (q : T.Rect5 sense b)
    (r : T.SmallE (!sense) c)
    (ab : T.lead sense a=b) (ac : T.brace sense a=c)
    (hx : x0 < l.length) (hy : y0 < l.length) (hz : z0 < l.length)
    (u : peek l x0 = (a,sense)) (v : peek l y0 = (b,sense)) (w : peek l z0 = (c,!sense)) :
    T.AlignedAt l x0 y0 z0 := by
  subst b;subst c
  have f := brace_two p r
  have g := brace_three p r
  simp only [AlignedAt,ties,ends,forall_mem_cons,not_mem_nil,false_implies,implies_true,and_true]
  constructor
  · simp only [Tied,Fits,pointed,positioned,u,v,w,rect_six p,rect_six q,little_four r]
    exact ⟨⟨⟨hx,by decide⟩,⟨hy,by decide⟩,lead_back p.1 _⟩,
      ⟨⟨hx,by decide⟩,⟨hz,by decide⟩,f⟩,⟨⟨hy,by decide⟩,⟨hz,by decide⟩,g⟩⟩
  · refine ⟨pack_rim p r hx hz u w (by decide) (by decide) ?_,
      pack_rim q r hy hz v w (by decide) (by decide) ?_⟩
    · have h := across_rim (p.1.pace sense 5) f (!sense)
      have l := pace_prev p.1 sense (k:=5) (by rw [rect_six p];decide)
      have m := pace_prev r.1 (!sense) (k:=2) (by rw [little_four r];decide)
      rw [rect_six p] at l
      rw [little_four r,Bool.not_not] at m
      rw [Bool.not_not,← l,← m] at h
      exact h
    · have h := across_rim (q.1.pace sense 2) g sense
      have m := pace_end r.1 (!sense)
      rw [little_four r] at m
      rw [show T.sweep (!sense) (T.pace (!sense) (T.brace sense a) 3) = _ from m] at h
      exact h

end


end Net
end Crown.Frame
