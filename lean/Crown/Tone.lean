import Crown.Combine

/-! A list is either a singleton, or an unordered pair with multiplicity. -/
namespace Crown

def Ink.code : Ink -> Nat
  | .o => 0 | .i => 1 | .j => 2 | .k => 3

instance : Inhabited Ink := ⟨.o⟩
instance : Inhabited Col := ⟨.x⟩

inductive Tone where
  | one (s : Ink)
  | two (s t : Ink)
  deriving DecidableEq, Repr, Inhabited

def twin (s t : Ink) := if s.code ≤ t.code then Tone.two s t else Tone.two t s

def Tone.first : Tone -> Ink
  | .one s | .two s _ => s

def Tone.last : Tone -> Ink
  | .one s | .two _ s => s

def Tone.has (p : Tone) (v : Ink) : Bool := p.first == v || p.last == v

def Tone.pair : Tone -> Bool
  | .one _ => false
  | .two _ _ => true

@[simp] theorem one_has (s v : Ink) : (Tone.one s).has v ↔ s=v := by
  simp [Tone.has,Tone.first,Tone.last]

@[simp] theorem twin_has (s t v : Ink) : (twin s t).has v ↔ s=v ∨ t=v := by
  unfold twin
  split <;> simp [Tone.has,Tone.first,Tone.last,or_comm]

@[simp] theorem twin_pair (s t : Ink) : (twin s t).pair = true := by
  unfold twin;split <;> rfl

theorem twin_swap (s t : Ink) : twin s t = twin t s := by
  cases s <;> cases t <;> rfl

theorem twin_inj {s t u : Ink} (h : twin s t = twin s u) : t=u := by
  revert h;cases s <;> cases t <;> cases u <;> decide

theorem twin_synced {i : Col} {s t u v : Ink} (h : twin s (mate i t) = twin u (mate i v)) :
    s ≠ u ↔ t ≠ v := by
  constructor
  · rintro n rfl
    rw [twin_swap,twin_swap u] at h
    exact n (twin_inj h)
  · rintro n rfl
    exact n (mate_inj (twin_inj h))

end Crown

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

def withFour (T : Net F) (a : Ray) (r : Row) :=
  twin (T.ink a) (if T.Can r then mate (T.col r) (T.ink a) else T.ink a)

def offer (T : Net F) (a : Ray) : Tone :=
  if T.val a = 4 then T.withFour a (T.home a)
  else if T.val a.rev = 4 then T.withFour a (T.home a.rev)
  else if T.val (T.side a) = 4 then T.withFour a (T.home (T.side a))
  else .one (T.ink a)

theorem offer_at (ha : T.ok a) (m : T.Touch a r) (v : deg r=4) :
    T.offer a = T.withFour a r := by
  unfold offer
  split
  next k => rw [touch_unique ha (T.touch_at a) m k v]
  next k =>
    split
    next l => rw [touch_unique ha (T.touch_far a) m l v]
    next l =>
      rcases m with rfl|rfl|rfl
      · exact (k v).elim
      · exact ite_eq_left v
      · exact (l v).elim

theorem offer_plain (p : T.plain a) : T.offer a = .one (T.ink a) := by
  simp [offer,p.1.1,p.1.2,p.2]

theorem paired (T : Net F) (a : Ray) : (T.offer a).pair ↔ ¬T.plain a := by
  unfold offer
  simp only [withFour,plain,free]
  split
  next h => simp [h]
  next h =>
    split
    next g => simp [g]
    next g =>
      split
      next l => simp [l]
      next l => simp [h,g,l,Tone.pair]

theorem see_four {l : Ink} (ha : T.ok a) (m : T.Touch a r) (v : deg r=4) :
    (T.withFour a r).has l ↔ T.showAt a l := by
  rw [withFour,twin_has]
  constructor
  · rintro (rfl|h)
    · exact T.shown a
    split at h
    next g =>
      let S := independent T (fun t => t=r) (by rintro _ _ rfl;exact g)
      exact ⟨S,(S.at_vertex ha m rfl).trans h⟩
    next => exact h ▸ T.shown a
  · intro k
    rcases two_modes ha m v k with e|⟨g,e⟩
    · exact Or.inl e.symm
    · exact Or.inr (by rw [ite_eq_left g,e])

theorem see {l : Ink} (ha : T.ok a) : (T.offer a).has l ↔ T.showAt a l := by
  by_cases v : T.val a = 4
  · rw [offer_at ha (T.touch_at a) v];exact see_four ha (T.touch_at a) v
  by_cases f : T.val a.rev = 4
  · rw [offer_at ha (T.touch_far a) f];exact see_four ha (T.touch_far a) f
  by_cases w : T.val (T.side a) = 4
  · have m : T.Touch a (T.home (T.side a)) := Or.inr (Or.inl rfl)
    rw [offer_at ha m w];exact see_four ha m w
  have p : T.plain a := ⟨⟨v,f⟩,w⟩
  rw [offer_plain p,one_has]
  exact ⟨fun e => e ▸ T.shown a,fun ⟨S,k⟩ => (p.fixed ha S).symm.trans k⟩
end


end Net
end Crown.Frame
