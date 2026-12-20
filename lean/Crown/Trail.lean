import Crown.Data

/-! A path carries an integer recording the power read at color x. -/

namespace Crown.Frame
open Col Class21 List
variable {d : Job} (F : Frame d)

structure Path where
  w : List F.Edge
  t : Int

def samePath : Setoid F.Path where
  r p q := F.Same p.w q.w (q.t-p.t)
  iseqv := by
    constructor
    · intro p
      rw [Int.sub_self]
      exact Join.refl _
    · intro p q h
      rw [show p.t-q.t = -(q.t-p.t) by omega]
      exact Join.symm h
    · intro p q r h k
      rw [show r.t-p.t = q.t-p.t + (r.t-q.t) by omega]
      exact Join.trans h k

abbrev Trail := Quotient F.samePath

def put (w : List F.Edge) (t : Int) : F.Trail := Quotient.mk F.samePath {w,t}

def push (p : F.Trail) (w : List F.Edge) (t : Int) : F.Trail :=
  Quotient.lift (s := F.samePath) (fun u => F.put (u.w++w) (u.t+t))
    (by
      intro a b eq
      apply Quotient.sound
      change F.Same (a.w++w) (b.w++w) (b.t+t-(a.t+t))
      rw [show b.t+t-(a.t+t) = b.t-a.t by omega]
      exact Join.append eq w) p

theorem push_push (p : F.Trail) (u v : List F.Edge) (m n : Int) :
    F.push (F.push p u m) v n = F.push p (u++v) (m+n) := by
  refine Quotient.inductionOn p ?_
  intro a
  change F.put ((a.w++u)++v) ((a.t+m)+n) = F.put (a.w++(u++v)) (a.t+(m+n))
  rw [append_assoc,Int.add_assoc]

@[simp] theorem push_nil (p : F.Trail) : F.push p [] 0 = p := by
  refine Quotient.inductionOn p ?_
  rintro ⟨a,b⟩
  change F.put (a++[]) (b+0) = F.put a b
  rw [append_nil,Int.add_zero]

theorem push_same {u v : List F.Edge} {m n : Int} (p : F.Trail)
    (h : F.Same u v (n-m)) : F.push p u m = F.push p v n := by
  refine Quotient.inductionOn p ?_
  intro a
  apply Quotient.sound
  change F.Same (a.w++u) (a.w++v) (a.t+n-(a.t+m))
  rw [show a.t+n-(a.t+m) = n-m by omega]
  simpa only [append_nil] using Join.context h a.w []

theorem push_law {u : List F.Edge} {n : Int} (p : F.Trail)
    (h : F.Laws u n) : F.push p u n = p := by
  have l : F.Same [] u (n-0) := by simpa using Join.rule h
  exact (F.push_same p l).symm.trans (F.push_nil p)

theorem distinguish (ok : F.Consistent) (m n : Int) :
    F.put [] m = F.put [] n -> m = n := by
  intro eq
  have h := ok (n-m) (Quotient.exact eq)
  omega

def toCorner (g : F.G) : Col -> List F.Edge
  | x => []
  | y => [(x,g)]
  | z => [(x,g),(y,g)]

def back (g : F.G) : Col -> List F.Edge
  | x => []
  | y => [(y,g),(z,g)]
  | z => [(z,g)]

theorem home (p : F.Trail) (g : F.G) (a : Col) :
    F.push p (F.toCorner g a ++ F.back g a) 0 = p := by
  have t := F.push_law p (.disk g .o)
  rw [emptyFace] at t
  cases a
  · exact F.push_nil p
  · exact t
  · exact t

theorem visit (p : F.Trail) (g : F.G) (a : Col) :
    F.push p (F.back g a ++ F.toCorner g a) 0 = p := by
  cases a
  · exact F.push_nil p
  · exact F.push_law p (.yz g)
  · exact F.push_law p (.zx g)

end Crown.Frame
