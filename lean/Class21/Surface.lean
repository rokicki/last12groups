import Class21.Raw

/-!
Pass through every cancelling pair. No two such faces can meet by
reduction. Vertex circuits therefore lose at most one consecutive dart.
-/
namespace Class21
open List
open Class12 (roll roll_perm)

abbrev Slot := Fin 10
def slot (b : Bool) (c : Cell) : Slot := ⟨(if b then c.val else c.val + 5)%10, by omega⟩
def back (s : Slot) : Slot := s + 5
def succ (s : Slot) : Slot :=
  if s.val < 5 then (if s = 4 then 0 else s+1) else (if s = 5 then 9 else s-1)
def pred (s : Slot) : Slot :=
  if s.val < 5 then (if s = 0 then 4 else s-1) else (if s = 9 then 5 else s+1)
def oriented (b : Bool) (x : L) := if b then x else bar x
def glyph (s : Slot) (i : I) : L :=
  oriented (s.val < 5) (ink i ⟨s.val%5, by omega⟩)

structure Surface (A : Type) where
  F : A → A
  G : A → A
  O : A → A
  GF : ∀ x, G (F x) = x
  FG : ∀ x, F (G x) = x
  OO : ∀ x, O (O x) = x
  five : ∀ x, F (F (F (F (F x)))) = x
  S : A → Slot
  K : A → I
  move : ∀ x, S (F x) = succ (S x)
  eqK : ∀ x, K (F x) = K x
  labels : ∀ x, glyph (S (O x)) (K (O x)) = bar (glyph (S x) (K x))
  diff : ∀ x, S (O x) ≠ back (S x)
  Z : List (List A)
  full : ∀ x, x ∈ Z.flatten
  nd : Z.flatten.Nodup
  ne : ∀ z ∈ Z, z ≠ []
  vertex : ∀ z ∈ Z, z.map (O ∘ F) = roll z
  gap : 3*Z.flatten.length < 10*Z.length

namespace Raw
variable {A : Type} (r : Raw A)
def keep (a : A) := good (r.cell a)
abbrev B := {a : A // r.keep a}
def V (a : A) := r.H (r.F a)

theorem sameKind (a : A) : r.keep (r.F a) = r.keep a := by
  unfold keep
  rw [r.move]
  exact (by decide : ∀ b c, good (stride b c) = good c) _ _

theorem otherKind (a : A) (h : r.keep a = false) : r.keep (r.H a) = true := by
  obtain ⟨i,a₁,_⟩ := r.inked a
  obtain ⟨j,a₂,_⟩ := r.inked (r.H a)
  have m := a₂.symm.trans ((r.matched a).trans a₁)
  exact (by decide : ∀ c d i j, good c = false → d ≠ c →
    ink j d = ink i c → good d = true) _ _ _ _ h (r.diff a) m

theorem twice (a : A) (h : r.keep a = false) : r.F (r.F a) = a := by
  have l := r.around a
  unfold keep at h
  rw [h] at l
  exact l

theorem nextGood (a : A) (h : r.keep a = false) : r.keep (r.V a) = true :=
  r.otherKind _ ((r.sameKind a).trans h)

def first (a : A) : r.B :=
  if h : r.keep a then ⟨a,h⟩ else ⟨r.V a,r.nextGood a (by simpa using h)⟩
def forth (a : r.B) : r.B := ⟨r.F a.val,(r.sameKind a.val).trans a.property⟩
def prior (a : r.B) : r.B :=
  ⟨r.G a.val,by rw [← r.sameKind,r.FG]; exact a.property⟩
def across (a : r.B) := r.first (r.H a.val)

theorem val_first (a : A) (h : r.keep a = true) : (r.first a).val = a := by
  simp [first,h]
theorem skip_first (a : A) (h : r.keep a = false) : (r.first a).val = r.V a := by
  simp [first,h]

theorem invol (a : r.B) : r.across (r.across a) = a := by
  apply Subtype.ext
  change (r.first (r.H (r.first (r.H a.val)).val)).val = a.val
  cases b : r.keep (r.H a.val)
  · rw [r.skip_first _ b,V,r.HH,r.skip_first _ ((r.sameKind _).trans b),V,r.twice _ b,r.HH]
  · rw [r.val_first _ b,r.HH,r.val_first _ a.property]

def place (a : r.B) := slot (r.flag a.val) (r.cell a.val)
def key (a : r.B) : I := (r.label a.val).1 - (ink 0 (r.cell a.val)).1
def read (a : A) := oriented (r.flag a) (r.label a)

theorem step_place (a : r.B) : r.place (r.forth a) = succ (r.place a) := by
  simp only [place,forth,r.same,r.move]
  exact (by decide : ∀ b k, good k → slot b (stride b k) = succ (slot b k)) _ _ a.property

theorem step_key (a : r.B) : r.key (r.forth a) = r.key a := by
  obtain ⟨s,h,g⟩ := r.inked a.val
  have e : ∀ i k, (ink i k).1 - (ink 0 k).1 = i := by decide
  simp only [key,forth,h,g,e]

theorem read_letter (a : r.B) : glyph (r.place a) (r.key a) = r.read a.val := by
  obtain ⟨s,h,_⟩ := r.inked a.val
  unfold key place read
  rw [h]
  exact (by decide : ∀ b i k, good k →
    glyph (slot b k) ((ink i k).1 - (ink 0 k).1) = oriented b (ink i k)) _ _ _ a.property

theorem opposite (a : A) : r.read (r.H a) = bar (r.read a) := by
  rw [read,read,r.matched,r.flip]
  cases r.flag a <;> simp [oriented]

theorem pair_read (a : A) (h : r.keep a = false) :
    r.read (r.F a) = bar (r.read a) := by
  obtain ⟨i,e,f⟩ := r.inked a
  rw [read,read,f,e,r.same,r.move]
  exact (by decide : ∀ b i k, good k = false →
    oriented b (ink i (stride b k)) = bar (oriented b (ink i k))) _ _ _ h

theorem proper (a : r.B) : glyph (r.place (r.across a)) (r.key (r.across a)) =
    bar (glyph (r.place a) (r.key a)) := by
  rw [r.read_letter,r.read_letter,across]
  cases h : r.keep (r.H a.val)
  · rw [r.skip_first _ h,V,r.opposite,r.pair_read _ h,barbar,r.opposite]
  · rw [r.val_first _ h,r.opposite]

theorem changed (a : r.B) : r.place (r.across a) ≠ back (r.place a) := by
  unfold place across
  have g : good (r.cell (r.first (r.H a.val)).val) := (r.first _).property
  cases h : r.keep (r.H a.val)
  · rw [r.skip_first _ h,V] at g ⊢
    rw [r.flip,r.same,r.flip,Bool.not_not]
    exact (by decide : ∀ b c d, good c → good d →
      slot b d ≠ back (slot b c)) _ _ _ a.property g
  · rw [r.val_first _ h,r.flip]
    exact (by decide : ∀ b c d, good c → good d → d ≠ c →
      slot (!b) d ≠ back (slot b c)) _ _ _ a.property h (r.diff _)

def emit (a : A) : List r.B := if h : r.keep a then [⟨a,h⟩] else []
def thin (l : List A) := l.flatMap r.emit

theorem thin_val (l : List A) :
    (r.thin l).map Subtype.val = l.filter r.keep := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    unfold thin at ih ⊢
    cases h : r.keep a <;> simp [emit,h,ih]

theorem thin_nonempty {z : List A} (hz : z ∈ r.Z) : r.thin z ≠ [] := by
  obtain ⟨a,m⟩ := exists_mem_of_ne_nil z (r.ne z hz)
  have c : r.V a ∈ z :=
    (roll_perm z).subset (by rw [← r.vertex z hz]; exact mem_map_of_mem m)
  intro e
  have h : z.filter r.keep = [] := by rw [← r.thin_val,e,map_nil]
  have absent (a : A) (m : a ∈ z) (hm : r.keep a) : False := by
    have b := mem_filter.mpr ⟨m,hm⟩
    rw [h] at b
    exact not_mem_nil b
  cases eq : r.keep a
  · exact absent _ c (r.nextGood _ eq)
  · exact absent _ m eq

theorem thin_path {z : List A} {a b : A} (h : a :: z.map r.V = z ++ [b]) :
    r.first a :: (r.thin z).map (r.across ∘ r.forth) = r.thin z ++ [r.first b] := by
  induction z generalizing a with
  | nil => simp at h; rw [h]; rfl
  | cons x z ih =>
    rw [cons_append,cons.injEq,map_cons] at h
    obtain ⟨rfl,h⟩ := h
    have w := ih h
    unfold thin at w ⊢
    rw [flatMap_cons,map_append,append_assoc]
    cases e : r.keep a
    · have f : r.first a = r.first (r.V a) :=
        Subtype.ext ((r.skip_first _ e).trans (r.val_first _ (r.nextGood a e)).symm)
      rw [f,emit,dite_eq_right (by simp [e])]
      exact w
    · rw [emit,dite_eq_left e]
      change r.first a :: r.first (r.V a) :: (r.thin z).map (r.across ∘ r.forth) = ⟨a,e⟩ :: (r.thin z ++ [r.first b])
      unfold thin
      rw [w,show r.first a = ⟨a,e⟩ from Subtype.ext (r.val_first a e)]

theorem thin_rotate {z : List A} (hz : z ∈ r.Z) :
    (r.thin z).map (r.across ∘ r.forth) = roll (r.thin z) := by
  obtain ⟨a,t,rfl⟩ := exists_cons_of_ne_nil (r.ne z hz)
  have g : a :: (a::t).map r.V = (a::t) ++ [a] := congrArg (cons a) (r.vertex _ hz)
  have k := r.thin_path g
  obtain ⟨x,l,e⟩ := exists_cons_of_ne_nil (r.thin_nonempty hz)
  rw [e,cons_append,cons.injEq] at k
  rw [e,roll,k.2,k.1]

theorem thin_all : (r.Z.map r.thin).flatten = r.thin r.Z.flatten := by
  generalize r.Z = Z
  induction Z <;> simp [thin] at * <;> assumption

theorem surface : Nonempty (Surface r.B) := by
  have h : (r.Z.map r.thin).flatten.map Subtype.val = r.Z.flatten.filter r.keep :=
    by rw [r.thin_all,r.thin_val]
  refine ⟨r.forth,r.prior,r.across,fun a => Subtype.ext (r.GF a.val),
    fun a => Subtype.ext (r.FG a.val),r.invol,?_,r.place,r.key,r.step_place,
    r.step_key,r.proper,r.changed,r.Z.map r.thin,?_,?_,?_,?_,?_⟩
  · intro a
    have v := r.around a.val
    rw [show good (r.cell a.val) = true from a.property] at v
    exact Subtype.ext v
  · intro a
    have i : a.val ∈ r.Z.flatten.filter r.keep := mem_filter.mpr ⟨r.full _,a.property⟩
    rw [← h] at i
    obtain ⟨b,q,j⟩ := mem_map.mp i
    exact Subtype.ext j ▸ q
  · have k : ((r.Z.map r.thin).flatten.map Subtype.val).Nodup := by
      rw [h]; exact r.nd.filter _
    exact k.of_map _ (fun _ _ n eq => n (congrArg Subtype.val eq))
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hz
    exact r.thin_nonempty hx
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hz
    exact r.thin_rotate hx
  · rw [length_map,← length_map (f:=Subtype.val),h]
    exact r.gap

end Raw
end Class21
