import Five.Admit

/-! Starting at a midpoint, enumerate all paths which can still
fit in the budget. A saved minimum is only used for pruning. -/
namespace Crown.Frame.Sight
open List Col
variable {α : Type} {u v : Nat} {c : Col} {s t : Tone}

open Class12 (roll)


namespace Route
variable {i j k m n d : Nat} {a b : Leg} {p q l r g : List Leg} {x y z : Int}

variable {G : Index} {ok : Guard} {M N : Level} {s₀ : Point} {t₀ : Stair}

theorem Admission.recover (h : Admission g ok M i l j) (v : loss l < x) :
    back l ∈ trace (table (back g)) (build (table g) ok M l.length) (j,rise l) x := by
  induction l using from_right generalizing j x with
  | z =>
    have u := possible_of h.saved v
    erw [length_nil,build,trace,ite_eq_left u]
    exact mem_singleton.mpr rfl
  | s p a ih =>
    obtain ⟨k,f,w⟩ := way_append.mp h.path
    have t := h.left f w
    obtain ⟨rfl,rfl⟩ := (show a.src=k ∧ a.dst=j from w)
    have u := possible_of h.saved v
    have b : rev a ∈ back g := mem_map_of_mem (mem_reverse.mpr (h.sub (by simp)))
    simp only [length_append,length_cons,length_nil,build] at u ⊢
    have y : (build (table g) ok M p.length).isEmpty = false := by
      cases p.length <;> rfl
    erw [trace,ite_eq_left u,y,ite_eq_right (by decide : false≠true),back_append,back_cons,
      back_nil,nil_append,singleton_append]
    apply over_cases (index_mem Leg.src b)
    refine mem_map.mpr ⟨back p,?_,rfl⟩
    change back p ∈ trace _ _ (a.src,rise (p++[a]) + -a.jump) (x-a.loss)
    simp only [rise_append,rise_cons,rise_nil,Int.add_zero,Int.add_neg_cancel_right]
    simp only [loss_append,loss_cons,loss_nil,Int.add_zero] at v
    exact ih t (by omega)

theorem Admission.nonempty (h : Admission g ok M i l j) :
    (last (build (table g) ok M l.length)).isEmpty = false := by
  obtain ⟨_,e,_⟩ := h.saved
  exact Std.HashMap.isEmpty_eq_false_iff_exists_mem.mpr
    ⟨_,Std.HashMap.mem_iff_isSome_getElem?.mpr (by rw [e];rfl)⟩

theorem recovered_pair {ok' : Guard}
    (u : Admission g ok M i p k) (v : Admission (back g) ok' N i (back q) k)
    (b : loss (p++q) < x) (z : rise (p++q) = 0) :
    p++q ∈ joint (table g) (table (back g)) (build (table g) ok M p.length)
      (build (table (back g)) ok' N (back q).length) x := by
  obtain ⟨a,h,r⟩ := u.saved.listing
  obtain ⟨c,e,t⟩ := v.saved
  rw [loss_back] at t
  rw [loss_append] at b
  rw [rise_append] at z
  have eq : rise (back q) = rise p := by rw [rise_back];omega
  rw [eq] at e
  apply over_cases h
  rw [joinAt,e]
  simp only [ite_eq_left (show a+c<x by omega)]
  have y := u.recover (x:=x-c) (by omega)
  have w := v.recover (x:=x-loss (back p)) (by rw [loss_back,loss_back];omega)
  rw [back_back,back_back,eq] at w
  apply over_cases y
  exact mem_map.mpr ⟨_,w,by rw [back_back]⟩

end Route
end Crown.Frame.Sight
