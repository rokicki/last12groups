import Five.Charges

/-! Three labeled neighbors in the star of a medium center. -/
namespace Crown.Frame.Sight
open List Col
variable {α : Type} {u v : Nat} {c : Col} {s t : Tone}

open Class12 (roll)

variable {P : Fees} {C : Registry} {S : Stock} {b : Bundle} {p : Pin} {G : Graph} {e : Line}


theorem front_key (D : Book Key) (n : Nat) (h f : Bool) :
    (frontEdge D (16*(n/16)) h f).key = (frontEdge D n h f).key := by
  unfold frontEdge decode
  rw [show 16*(n/16)/16=n/16 by omega]
  cases h <;> cases f <;> rfl

end Crown.Frame.Sight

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

theorem partial_at (ha : T.ok a) (f : Nat → Star) (dir : Bool)
    (s : ∀ k<T.val a, f k=[] ∨ f k=T.viewStar (T.base a) dir (T.pace dir a k).rev) :
    T.Admits (T.base a) dir a
      ⟨T.viewStar (T.base a) dir a,(range (T.val a)).map f⟩ := by
  let l := T.course dir a
  have n : l.Nodup := (course_perm T dir a).symm.nodup ha.nd
  refine ⟨rfl,fun b => f (l.idxOf b),?_,?_⟩
  · apply List.ext_getElem
    · rw [length_map,length_map,length_range,course_length]
    intro i _ h
    rw [getElem_map,getElem_range,getElem_map]
    exact congrArg f (n.idxOf_getElem i (lt_of_lt_of_eq h (length_map _))).symm
  · intro b h
    obtain ⟨k,w,rfl⟩ := mem_iff_getElem.mp h
    dsimp only
    rw [n.idxOf_getElem k w]
    have u : k<T.val a := by rwa [← course_length T dir a]
    have e : (T.course dir a)[k] = T.pace dir a k := by
      simp only [course_walk ha,walk_get u,pace]
    rw [e];exact s k u

theorem partial_rose (ha : T.ok a) (dir : Bool) :
    T.Admits (T.base a) dir a
      (partialView (T.viewStar (T.base a) dir a) (T.edgeView (T.base a) dir a)) := by
  rw [partialView,view_len]
  apply partial_at ha
  intro i h
  suffices threeAt (T.viewStar (T.base a) dir a) (T.edgeView (T.base a) dir a) i = [] ∨
      threeAt (T.viewStar (T.base a) dir a) (T.edgeView (T.base a) dir a) i =
      (T.viewEnd (T.base a) dir (T.pace dir a i).rev).star by
    rcases this with b|b
    · exact .inl b
    rw [b,viewEnd];split
    · exact .inr rfl
    · exact .inl rfl
  rw [threeAt,view_len]
  split
  next e => subst i;exact .inr rfl
  split
  next e => subst i;exact .inr rfl
  split
  next e =>
    have p := pace_prev ha dir (show 0 < T.val a by omega)
    rw [show prevN (T.val a) 0=i by simp [prevN];omega] at p
    rw [p];exact .inr rfl
  · exact .inl rfl

theorem compact_front (t : T.Ready C) (ha : T.ok a) (dir : Bool) :
    ∃ f, (frontEdge C.D (16*(T.naked C a).natAbs) a.2 f).key =
      (T.edgeView (T.base a) dir a).key := by
  obtain ⟨f,h⟩ := front_actual t ha dir
  exact ⟨f,by rw [naked_mag,front_key,h]⟩

theorem partial_key {f g : Sight.Edge} (e : f.key=g.key) (w : Star) :
    partialView w f = partialView w g := by
  simp only [Sight.Edge.key,Key.mk.injEq] at e
  unfold partialView threeAt
  simp only [e.2.1,e.2.2.1,e.2.2.2.1]

end


end Net
end Crown.Frame
