import Crown.Trail

/-! The three generators act by moving the frame and extending the trail. -/
namespace Crown.Frame
open Col
variable {d : Job} (F : Frame d)

abbrev Point := Prod F.G F.Trail

def fee : Col -> Int -> Int
  | x, n => n
  | _, _ => 0

def step (p : F.Point) (a : Col) (n : Int) : F.Point :=
  let g := F.go p.1 a n
  (g,F.push (F.push p.2 (F.toCorner p.1 a) (fee a n)) (F.back g a) 0)

@[simp] theorem step_zero (p : F.Point) (a : Col) : F.step p a 0 = p := by
  rcases p with ⟨g,w⟩
  have h : fee a 0 = 0 := by cases a <;> rfl
  simp only [step,F.zero,F.push_push,h,Int.add_zero,F.home]

@[simp] theorem step_x (g : F.G) (w : F.Trail) (n : Int) :
    F.step (g,w) x n = (F.go g x n,F.push w [] n) := by
  simp only [step,toCorner,fee,back,F.push_nil]

theorem detour (w : F.Trail) (g : F.G) (a : Col) (t : Int) :
    F.push (F.push w (F.back g a) 0) (F.toCorner g a) t = F.push w [] t := by
  conv =>
    rhs
    rw [<- F.visit w g a, F.push_push, List.append_nil]
  rw [F.push_push]

theorem step_add (p : F.Point) (a : Col) (m n : Int) :
    F.step (F.step p a m) a n = F.step p a (m+n) := by
  rcases p with ⟨g,w⟩
  have h : fee a m + fee a n = fee a (m+n) := by
    cases a <;> simp [fee]
  simp only [step,F.add,F.detour]
  rw [F.push_push w _ [] _ _,List.append_nil,h]

theorem step_row (p : F.Point) (s : Ink) :
    F.step (F.step (F.step p x (entry d s x)) y (entry d s y)) z (entry d s z) = p := by
  rcases p with ⟨g,w⟩
  let a := entry d s x
  let b := entry d s y
  let c := entry d s z
  let r := F.go g x a
  let t := F.go r y b
  have rt : F.go t z c = g := F.row g s
  have skip (u : F.Trail) :
      F.push (F.push u [(y,t),(z,t)] 0) [(x,t),(y,t)] 0 = F.push u [(y,t)] 0 := by
    have h := congrArg (fun v => F.push v [(y,t)] 0) (F.push_law u (.yz t))
    rw [F.push_push] at h
    rw [F.push_push]
    exact h
  let u := F.push (F.push w [] a) [(x,r)] 0
  rw [step_x]
  change (F.go t z c,
    F.push (F.push (F.push u [(y,t),(z,t)] 0) [(x,t),(y,t)] 0)
      [(z,F.go t z c)] 0) = (g,w)
  rw [skip,rt]
  congr 1
  have h := F.push_law w (.disk r s)
  change F.push w [(x,r),(y,t),(z,F.go t z c)] a = w at h
  rw [rt] at h
  unfold u
  simp only [F.push_push,Int.add_zero,List.nil_append,List.cons_append]
  exact h

theorem step_rotate {i j k : Col} {a b c : Int}
    (h : forall p, F.step (F.step (F.step p i a) j b) k c = p)
    (p : F.Point) : F.step (F.step (F.step p j b) k c) i a = p := by
  have e := h (F.step p i (-a))
  rw [step_add,Int.add_left_neg,step_zero] at e
  rw [e,step_add,Int.add_left_neg,step_zero]

theorem step_law (p : F.Point) (i : Col) :
    F.step (F.step (F.step p i (first d)) (succ i) 3) (pred i) (last d) = p := by
  cases i
  · exact F.step_row p .i
  · exact F.step_rotate (fun q => F.step_row q .j) p
  · exact F.step_rotate (F.step_rotate (fun q => F.step_row q .k)) p

end Crown.Frame
