import Five.Corners

/-! The two tests involving only the corners and triples.
A flank pair spends the nonnegative prices of its two apices. -/
namespace Crown.Frame.Sight
open List Col
variable {α : Type} {u v : Nat} {c : Col} {s t : Tone}

open Class12 (roll)

variable {P : Fees} {C : Registry} {S : Stock} {b : Bundle} {p : Pin} {G : Graph} {e : Line}

variable {s : Loop} {k : Nat} {x y z : Int} {a d i j : Nat}

abbrev Angles := Std.HashSet Pin
abbrev Strips := Std.HashSet Slot

def faceTest (P : Fees) (m : Angles) :=
  let l := m.toList
  let fromFirst := gather Prod.fst Prod.snd l
  l.all fun r =>
    let w := P.bend r
    if w < 0 then
      (choices fromFirst r.2).all fun c =>
        !m.contains (c,r.1) || decide (0 ≤ w + P.bend (r.2,c) + P.bend (c,r.1))
    else true

variable {m : Angles} {t : Strips} {r : Pin} {u v : Nat}

def Potential (P : Fees) (m : Angles) (r : Pin) :=
  touches P.watch r → r ∈ m

theorem from_negative (q : faceTest P m)
    (f : Potential P m (a,i)) (g : Potential P m (i,j)) (h : Potential P m (j,a))
    (w : P.bend (a,i) < 0) :
    0 ≤ P.bend (a,i) + P.bend (i,j) + P.bend (j,a) := by
  obtain ⟨l,b⟩ := watched w
  have fa := f (by simp [touches,Std.HashSet.contains_iff_mem,l])
  have gb := g (by simp [touches,Std.HashSet.contains_iff_mem,b])
  have ha := h (by simp [touches,Std.HashSet.contains_iff_mem,l])
  have y := pass_case q (Std.HashSet.mem_toList.mpr fa)
  simp only [w,↓reduceIte] at y
  have z := pass_case y (gather_mem Prod.fst Prod.snd (Std.HashSet.mem_toList.mpr gb))
  simpa [Std.HashSet.contains_iff_mem,ha] using z

theorem face_safe (q : faceTest P m)
    (f : Potential P m (a,i)) (g : Potential P m (i,j)) (h : Potential P m (j,a)) :
    0 ≤ P.bend (a,i) + P.bend (i,j) + P.bend (j,a) := by
  by_cases e : P.bend (a,i) < 0
  · exact from_negative q f g h e
  by_cases e : P.bend (i,j) < 0
  · have := from_negative q g h f e; omega
  by_cases e : P.bend (j,a) < 0
  · have := from_negative q h f g e; omega
  omega

def Edge.flanks (g : Edge) := g.l.four && g.r.four

def arrangements (t : Strips) := t.toList.flatMap (fun (w,i,j) => [(w,i,j),(w,j,i)])

def bandTest (D : Book Key) (P : Fees) (m : Angles) (t : Strips) :=
  let ranges := gather Prod.fst Prod.snd (arrangements t)
  P.focus.toList.all fun n =>
    (decode D n).flanks &&
    (choices ranges (n:Int)).all fun (i,j) =>
      (choices ranges (-(n:Int))).all fun (u,v) =>
        !(m.contains (u,i) && m.contains (v,j)) ||
        decide (0 ≤ P.bandFee n (pairKey i j) + P.bandFee (-n) (pairKey u v) +
          P.tipFee (u,i) + P.tipFee (v,j))

theorem arrangement (h : (x,pairKey i j) ∈ t) : (x,i,j) ∈ arrangements t := by
  apply over_cases (Std.HashSet.mem_toList.mpr h)
  by_cases r : i ≤ j
  · simp [pairKey,Nat.min_eq_left r,Nat.max_eq_right r]
  · have l : j ≤ i := by omega
    simp [pairKey,Nat.min_eq_right l,Nat.max_eq_left l]

variable {D : Book Key}
theorem flanks (q : bandTest D P m t) (g : a ∈ P.focus) :
    (decode D a).flanks := by
  have f := pass_case q (Std.HashSet.mem_toList.mpr g)
  exact (Bool.and_eq_true_iff.mp f).1

theorem band_safe (q : bandTest D P m t) (g : a ∈ P.focus)
    (hp : ((a:Int),pairKey i j) ∈ t) (hn : (-(a:Int),pairKey u v) ∈ t)
    (l : (u,i) ∈ m) (b : (v,j) ∈ m) :
    0 ≤ P.bandFee a (pairKey i j) + P.bandFee (-a) (pairKey u v) +
          P.tipFee (u,i) + P.tipFee (v,j) := by
  have f := pass_case q (Std.HashSet.mem_toList.mpr g)
  have y := (Bool.and_eq_true_iff.mp f).2
  have z := pass_case y (gather_mem Prod.fst Prod.snd (arrangement hp))
  have e := pass_case z (gather_mem Prod.fst Prod.snd (arrangement hn))
  simpa only [Std.HashSet.contains_iff_mem.mpr l,Std.HashSet.contains_iff_mem.mpr b,
    Bool.and_self,Bool.not_true,Bool.false_or,decide_eq_true_eq] using e

def angleTest (C : Registry) (P : Fees) (S : Stock) :=
  let m := corners P S
  faceTest P m && bandTest C.D P m (bandSlots P S)

end Crown.Frame.Sight
