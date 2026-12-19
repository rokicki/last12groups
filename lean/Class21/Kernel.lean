import Class21.Word
/-!
The four pentagons in the kernel of a,b |-> 1 mod 4. The insertions of the
two orders of a cancelling pair make the letter actions invertible.
-/

namespace Class21

open List
abbrev I := Fin 4
abbrev L := I × Bool
def pos (i : I) : L := (i,true)
def neg (i : I) : L := (i,false)
def bar (e : L) : L := (e.1,!e.2)
@[simp] theorem barbar (x : L) : bar (bar x) = x := by simp [bar]
@[simp] theorem bar_pos (i : I) : bar (pos i) = neg i := rfl
@[simp] theorem bar_neg (i : I) : bar (neg i) = pos i := rfl

def pent (i : I) : List L := [pos i,pos (i+2),neg (i+1),neg i,neg (i+3)]

inductive Laws : Rules L
  | pentagon (i : I) : Laws (pent i) 0
  | bigon (e : L) : Laws [e,bar e] 0

def words : Setoid (List L) where
  r u v := Join Laws u v 0
  iseqv := ⟨Join.refl, fun h => by simpa using Join.symm h, fun h g => by simpa using Join.trans h g⟩

abbrev K := Quotient words
def pt : List L → K := Quotient.mk words
def one := pt []

def step (g : K) (e : L) : K :=
  Quotient.lift (fun w => pt (w++[e]))
    (fun u v eq => by
      apply Quotient.sound
      change Join Laws u v 0 at eq
      exact eq.append [e]) g

def act (g : K) : List L → K
  | [] => g
  | e::w => act (step g e) w

@[simp] theorem act_append (g : K) (u v) :
    act g (u++v) = act (act g u) v := by
  induction u generalizing g <;> simp [act, *]

@[simp] theorem act_pt (u v) : act (pt u) v = pt (u++v) := by
  induction v generalizing u with
  | nil => simp [act]
  | cons e v ih =>
    change act (pt (u++[e])) v = _
    rw [ih]; simp

theorem act_law (g : K) {w} (h : Laws w 0) : act g w = g := by
  induction g using Quotient.inductionOn with
  | _ u =>
    change act (pt u) w = pt u
    rw [act_pt]
    apply Quotient.sound
    change Join Laws (u++w) u 0
    simpa using (Join.rule h).symm.context u []

@[simp] theorem act_pent (g : K) (i : I) : act g (pent i) = g :=
  act_law g (.pentagon i)

@[simp] theorem undo (g : K) (x : L) : step (step g x) (bar x) = g :=
  act_law g (.bigon x)

theorem step_inj (x : L) {g h} (e : step g x = step h x) : g=h := by
  simpa using congrArg (fun z => step z (bar x)) e

abbrev Label := K × L

def trace (g : K) : List L → List Label
  | [] => []
  | e::w => (g,e)::trace (step g e) w

@[simp] theorem trace_append (g : K) (u v) :
    trace g (u++v) = trace g u ++ trace (act g u) v := by
  induction u generalizing g <;> simp [trace,act, *]

@[simp] theorem trace_letters (g : K) (w) : (trace g w).map Prod.snd = w := by
  induction w generalizing g <;> simp [trace, *]

@[simp] theorem trace_length (g : K) (w) : (trace g w).length = w.length := by
  simpa only [length_map] using congrArg List.length (trace_letters g w)

/-- Only the lift at the identity of the zeroth pentagon gets a charge. -/
noncomputable def toll (g : K) (s : I) : Int := by
  classical
  exact if g=one ∧ s=0 then 1 else 0

inductive Lift : Rules Label
  | pentagon (g : K) (i : I) : Lift (trace g (pent i)) (toll g i)
  | bigon (g : K) (e : L) : Lift (trace g [e,bar e]) 0

theorem grow_lift {u v n} (h : Grow Laws u v n) (g : K) :
    ∃ z, Grow Lift (trace g u) (trace g v) z := by
  induction h with
  | refl => exact ⟨_,.refl⟩
  | more _ ins ih =>
    obtain ⟨_,h⟩ := ih
    obtain ⟨s,t,w,rfl,rfl,hw⟩ := ins
    have H : (∃ c, Lift (trace (act g s) w) c) ∧ Laws w 0 := by
      cases hw with
      | bigon x => exact ⟨⟨_,.bigon _ _⟩,.bigon _⟩
      | pentagon i => exact ⟨⟨_,.pentagon _ _⟩,.pentagon _⟩
    obtain ⟨⟨c,hc⟩,h0⟩ := H
    exact ⟨_,h.more (k:=c) ⟨trace g s,trace (act g s) t,_,trace_append _ _ _,
      by rw [trace_append,trace_append,act_append,act_law _ h0],hc⟩⟩

theorem same_lift {u v} (h : pt u = pt v) (g : K) :
    ∃ z, Join Lift (trace g u) (trace g v) z := by
  have a : Join Laws u v 0 := Quotient.exact h
  obtain ⟨w,i,j,e,f,_⟩ := a
  obtain ⟨_,p⟩ := grow_lift e g
  obtain ⟨_,q⟩ := grow_lift f g
  exact ⟨_,_,_,_,p,q,rfl⟩

end Class21
