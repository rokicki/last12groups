import Five.Recovery

/-! Global lower bounds are valid for every terminal part of an
inexpensive closed walk. They allow the ending state to vary. -/
namespace Crown.Frame.Sight
open List Col
variable {α : Type} {u v : Nat} {c : Col} {s t : Tone}

open Class12 (roll)


namespace Route
variable {i j k m n d : Nat} {a b : Leg} {p q l r g : List Leg} {x y z : Int}

variable {G : Index} {ok : Guard} {M N : Level} {s₀ : Point} {t₀ : Stair}

structure Circuit (g : List Leg) (i : Nat) (l : List Leg) : Prop where
  moves : way i l i
  sub : l ⊆ g
  high : above l
  balance : rise l=0
  low : 12 ≤ l.length
  upper : l.length ≤ 24
  cheap : loss l < cap l.length

theorem Circuit.reverse (h : Circuit g i l) : Circuit (back g) i (back l) :=
  ⟨h.moves.reverse,backward_sub h.sub,h.high.reverse h.balance,
    by simp [h.balance],by simpa using h.low,by simpa using h.upper,by simpa using h.cheap⟩

theorem Circuit.start (h : Circuit g i l) : i ∈ sources g :=
  h.moves.start h.sub (Nat.lt_of_lt_of_le (by decide) h.low)

theorem Circuit.global (h : Circuit g i (p++q)) (w : paid g)
    (e : way i p k) (_f : way k q i) :
    Admission g globalGate (starts g) i p k := by
  refine ⟨e,(append_subset.mp h.sub).1,h.high.left,
    collect_mem h.start (fun i => (i,(0:Int))) (fun _ => 0),?_⟩
  rintro r s j rfl _ _ z u
  have v := w.sub ((append_subset.mp h.sub).2)
  have b := w.sub ((append_subset.mp (append_subset.mp h.sub).1).2)
  have y := h.balance
  have a := h.low
  have t := h.cheap
  have c := h.upper
  have := v.bounds
  have := b.bounds
  simp only [rise_append,loss_append,length_append,cap,unitFee] at y a t c
  simp only [globalGate,Bool.and_eq_true,decide_eq_true_eq,cap,unitFee]
  constructor
  · apply decide_eq_true;omega
  · omega

theorem Circuit.guarded (h : Circuit g i (p++q)) (w : paid g)
    (e : way i p k) (f : way k q i) (u : x ≤ loss p) :
    gate (floors (back g) (table (back g))) (p++q).length p.length (k,rise p) x := by
  have r := h.reverse
  rw [back_append] at r
  have t := (r.global w.reverse f.reverse e.reverse).saved
  have y := h.balance
  have c := h.cheap
  have b := h.upper
  rw [rise_append] at y
  rw [loss_append] at c
  rw [length_append] at b
  rw [back_len,loss_back,rise_back,show -rise q=rise p by omega] at t
  rw [gate,floors,show (p++q).length - p.length = q.length by rw [length_append];omega,
    get_build _ _ _ (by omega)]
  exact possible_of t (by omega)

theorem Circuit.initial (h : Circuit g i l) (w : paid g) :
    gate (floors (back g) (table (back g))) l.length 0 (i,0) 0 :=
  Circuit.guarded (p:=[]) (q:=l) h w rfl h.moves (Int.le_refl _)

theorem Circuit.half (h : Circuit g i (p++q)) (w : paid g)
    (e : way i p k) (f : way k q i) :
    Admission g (gate (floors (back g) (table (back g))) (p++q).length) (blank i) i p k := by
  refine ⟨e,(append_subset.mp h.sub).1,h.high.left,improve_self _ _ _,?_⟩
  rintro r s j rfl a b z u
  rw [append_assoc] at h ⊢
  exact h.guarded w a (way_append.mpr ⟨k,b,f⟩) u

end Route
end Crown.Frame.Sight
