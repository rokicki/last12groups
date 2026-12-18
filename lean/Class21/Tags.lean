import Class21.Local

/-!
The first 13 tags are the three positive shapes. In the Lean numbering
the reverse of a corner i is i+13. The code of a suppressed slot is
irrelevant, since it is always handled separately.
-/
namespace Class21

abbrev Tag := Fin 26

def tagOf (m : Mode) (s : Slot) : Tag :=
  (show List Tag from match m.val with
  | 0 => [0,1,2,3,4,17,13,14,15,16]
  | 1 => [5,6,7,0,8,21,18,19,20,0]
  | _ => [9,10,0,11,12,25,22,23,0,24])[s.val]?.getD 0

def N (i : Tag) : Tag :=
  [1,2,3,4,0,6,7,8,5,10,11,12,9,17,13,14,15,16,21,18,19,20,25,22,23,24][i.val]?.getD 0
def P (i : Tag) : Tag :=
  [4,0,1,2,3,8,5,6,7,12,9,10,11,14,15,16,17,13,19,20,21,18,23,24,25,22][i.val]?.getD 0
def turn (i : Tag) : I :=
  [1,3,0,0,1,1,3,0,1,1,3,0,1,3,1,0,0,3,3,1,0,3,3,1,0,3][i.val]?.getD 0

def lastSlot (i : Tag) : Slot :=
  [0,1,2,3,4,0,1,2,4,0,1,3,4,6,7,8,9,5,6,7,8,5,6,7,9,5][i.val]?.getD 0
def lastDouble (i : Tag) : Bool := i=8 || i=11 || i=20 || i=23
def edgeHead (x : L) : I := x.1 + if x.2 then 1 else 0

def linked (l i : Tag) : Bool :=
  let s := succ (lastSlot l)
  let t := lastSlot i
  (lastDouble (N l) == lastDouble i) && (t != back s) &&
    ((glyph t 0).2 != (glyph s 0).2)

theorem big_test : ∀ (m : Mode) s, suppressed m s = false →
    lastSlot (tagOf m s) = s ∧
    lastDouble (tagOf m s) = suppressed m (pred s) ∧
    lastDouble (N (tagOf m s)) = suppressed m (succ s) ∧
    N (tagOf m s) = tagOf m (if suppressed m (succ s) then succ (succ s) else succ s) ∧
    P (tagOf m s) = tagOf m (if suppressed m (pred s) then pred (pred s) else pred s) := by
  decide +kernel

theorem labels_differ : ∀ a b i j, glyph b j = bar (glyph a i) →
    ((glyph b 0).2 != (glyph a 0).2) = true := by decide +kernel

theorem level_step : ∀ (m : Mode) s i, suppressed m s = false →
    edgeHead (bar (glyph (succ s) i)) = edgeHead (glyph s i) + turn (tagOf m s) := by
  decide +kernel

namespace Surface
variable {A : Type} (r : Surface A)
def Live (x : A) := r.small x = false
noncomputable def tag (x : A) := tagOf (r.mode x) (r.S x)
def lev (x : A) := edgeHead (glyph (r.S x) (r.K x))

theorem liveU {x : A} (h : r.Live x) : r.Live (r.U x) := (r.small_U x).trans h
theorem liveR {x : A} (h : r.Live x) : r.Live (r.R x) := (r.small_R x).trans h

theorem sides {x : A} (h : r.Live x) :
    lastSlot (r.tag x) = r.S x ∧ lastDouble (r.tag x) = r.small (r.G x) ∧
    lastDouble (N (r.tag x)) = r.small (r.F x) := by
  obtain ⟨a,b,c,_⟩ := big_test _ _ ((r.consistent _).2.trans h)
  have p := (r.consistent (r.G x)).2
  have q := (r.consistent (r.F x)).2
  rw [r.mode_G,r.move_G] at p
  rw [r.mode_F,r.move] at q
  exact ⟨a,b.trans p,c.trans q⟩

theorem compat {x : A} (h : r.Live x) : linked (r.tag x) (r.tag (r.U x)) := by
  obtain ⟨a,_,b⟩ := r.sides h
  obtain ⟨c,d,_⟩ := r.sides (r.liveU h)
  have e : r.small (r.G (r.U x)) = r.small (r.F x) := by
    have p := r.small_U (r.G (r.U x))
    rw [show r.U (r.G (r.U x)) = r.F x by simp [U,r.FG,r.OO]] at p
    exact p.symm
  simp only [linked,a,b,c,d,e,← r.move]
  unfold U
  simp only [beq_self_eq_true,Bool.true_and,Bool.and_eq_true]
  exact ⟨bne_iff_ne.mpr (r.diff _),labels_differ _ _ _ _ (r.labels _)⟩

theorem level {x : A} (h : r.Live x) : r.lev (r.U x) = r.lev x + turn (r.tag x) := by
  unfold lev U
  rw [r.labels,r.move,r.eqK]
  exact level_step _ _ _ ((r.consistent _).2.trans h)

/-- Compressed face permutations at ordinary corners. -/
noncomputable def next (x : A) : A :=
  if r.small (r.F x) then r.F (r.F x) else r.F x
noncomputable def prev (x : A) : A :=
  if r.small (r.G x) then r.G (r.G x) else r.G x

theorem next_live (x : A) : r.Live (r.next x) := by
  unfold next Live
  split
  · rename_i h
    exact Bool.not_eq_true' _ |>.mp (r.adjacent _ h)
  · rename_i h; simpa using h

theorem prev_live (x : A) : r.Live (r.prev x) := by
  unfold prev Live
  split
  · rename_i h
    cases m : r.small (r.G (r.G x)) with
    | false => rfl
    | true =>
      have p := r.adjacent _ m
      simp [r.FG,h] at p
  · rename_i h; simpa using h

theorem prev_next {x : A} (h : r.Live x) : r.prev (r.next x) = x := by
  unfold Live at h
  cases e : r.small (r.F x) <;> simp [prev,next,e,r.GF,h]
theorem next_prev {x : A} (h : r.Live x) : r.next (r.prev x) = x := by
  unfold Live at h
  cases e : r.small (r.G x) <;> simp [prev,next,e,r.FG,h]

theorem next_tag {x : A} (h : r.Live x) : r.tag (r.next x) = N (r.tag x) := by
  have m := (big_test _ _ ((r.consistent _).2.trans h)).2.2.2.1
  have p := (r.consistent (r.F x)).2
  rw [r.mode_F,r.move] at p
  unfold tag
  rw [m,p]
  cases e : r.small (r.F x) <;> simp [next,e,r.mode_F,r.move]

theorem prev_tag {x : A} (h : r.Live x) : r.tag (r.prev x) = P (r.tag x) := by
  have m := (big_test _ _ ((r.consistent _).2.trans h)).2.2.2.2
  have p := (r.consistent (r.G x)).2
  rw [r.mode_G,r.move_G] at p
  unfold tag
  rw [m,p]
  cases e : r.small (r.G x) <;> simp [prev,e,r.mode_G,r.move_G]

theorem across_arc (x : A) : r.U (r.prev x) = r.next (r.R x) := by
  have s : r.small (r.O x) = r.small (r.G x) := by
    rw [← r.small_U (r.G x)]
    simp [U,r.FG]
  cases h : r.small (r.G x)
  · simp [U,prev,R,next,r.FG,s,h]
  · have m := (r.small_iff _).mp h
    unfold U at m
    rw [r.FG] at m
    have e := congrArg r.O m
    rw [r.OO] at e
    simp [U,prev,R,next,r.FG,s,h,e]

theorem around_arc {x : A} (h : r.Live x) :
    r.U x = r.next (r.R (r.next x)) := by
  rw [← r.across_arc,r.prev_next h]

noncomputable def mate (x : A) : A :=
  if r.small x then x else r.U (r.prev x)

theorem mate_live {x : A} (h : r.Live x) : r.mate x = r.U (r.prev x) := by
  unfold Live at h
  simp [mate,h]

theorem mate_mate (x : A) : r.mate (r.mate x) = x := by
  cases e : r.small x
  · have h : r.Live x := e
    rw [r.mate_live h,r.mate_live (r.liveU (r.prev_live x)),r.across_arc (r.U (r.prev x)),r.RU,
        r.next_prev h]
  · simp [mate,e]

end Surface
end Class21
