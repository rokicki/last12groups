import Five.Facing
/-! Turn a circular list of known triangle colors into constraints on
the dual graph. Each spoke may carry its own additional information. -/
namespace Crown.Frame.Sight
open List Col
variable {α : Type} {u v : Nat} {c : Col} {s t : Tone}

variable {W : World α} {a : α} {k m : Cell} {L : List Fact}

def connection (u v : Nat) (c : Col) : List Fact :=
  [.add u (door c v),.add v (door c u)]

variable {β : Type}

def wheel (i : Col) (tone : β → Tone) (extra : Nat → Bool → β → List Fact)
    (first u : Nat) (h : Bool) : List β → List Fact
  | [] => [.link u first]
  | t::r =>
    let c := spoke i (!h)
    let v := addr u c
    .add u {tone := some (tone t)} ::
      (connection u (addr u (spoke i h)) (spoke i h) ++ connection u v c ++ extra u h t ++ wheel i tone extra first v (!h) r)

theorem truth_append {G : List Fact} : Truth W a (L++G) ↔ Truth W a L ∧ Truth W a G :=
  forall_mem_append

theorem truth_nil (W : World α) (a : α) : Truth W a [] := by simp [Truth]

theorem truth_door (e : W.step (W.locate a u) c = W.locate a v) :
    (door c v).Known W a u := by
  cases c <;> refine ⟨by simp [door],fun c t => ?_⟩ <;>
    cases c <;> simp [door,Cell.exit,e] <;> grind

theorem truth_connection (u : Nat) (c : Col) (W : World α) (a : α) :
    Truth W a (connection u (addr u c) c) := by
  unfold Truth connection
  rw [forall_mem_cons,forall_mem_cons]
  exact ⟨truth_door (W.walk a u c).symm,truth_door (by rw [W.walk,W.back]),truth_nil _ _⟩

theorem truth_color (e : W.tone (W.locate a u) = t) :
    Fact.TrueAt W a (.add u {tone := some t}) := by
  exact ⟨by simp [e],fun c _ => by cases c <;> simp [Cell.exit]⟩
end Crown.Frame.Sight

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

open Sight
variable {i0 : Col}
variable {sense : Bool} {axis : Col}

variable {β : Type} {m : Chamber T} {f : Ray → β}
  {tone : β → Tone} {extra : Nat → Bool → β → List Fact}

theorem wheel_aux {p : List Ray} {first u : Nat} {i : Col}
    (ha : T.ok a) (hb : T.ok b)
    (l : (T.world axis).locate m u = ha.front sense)
    (z : (T.world axis).locate m first = hb.front sense)
    (q : T.base a = Sight.rot axis i)
    (color : ∀ r ∈ a::p, tone (f r) = dye (inv axis) (T.viewTone sense r))
    (more : ∀ r ∈ a::p, ∀ (hr : T.ok r) n, (T.world axis).locate m n = hr.front sense →
      Truth (T.world axis) m (extra n r.2 (f r)))
    (path : (a::p).map (T.sweep sense) = p ++ [b]) :
    Truth (T.world axis) m (wheel i tone extra first u a.2 ((a::p).map f)) := by
  induction p generalizing a u
  all_goals
      have h := ha.sweep sense
      have k : T.base (T.sweep sense a) = Sight.rot axis i := (sweep_base ha _).trans q
      have g := at_spoke h k
      rw [sweep_snd] at g
      have eq : (T.world axis).locate m (addr u (spoke i (!a.2))) = h.front sense := by
        rw [World.walk,l,← front_side ha sense,front_step h.rev sense _ _ g]
        rw [front_rev h.rev,front_rev h,Bool.not_not]
      rw [map_cons,wheel]
      have y := more _ mem_cons_self ha _ l
      refine forall_mem_cons.mpr ⟨truth_color (by rw [l,front_read,color _ mem_cons_self]),
        truth_append.mpr ⟨truth_append.mpr ⟨truth_append.mpr ⟨truth_connection _ _ _ _,truth_connection _ _ _ _⟩,y⟩,?_⟩⟩
      simp only [map_cons,map_nil,nil_append,cons_append,cons.injEq] at path
  case nil =>
      rw [map_nil,wheel]
      have r : h.front sense = hb.front sense := by
        have e := path.1
        cases e
        rfl
      exact forall_mem_cons.mpr ⟨eq.trans (r.trans z.symm),truth_nil _ _⟩
  case cons c p ih =>
      obtain ⟨rfl,r⟩ := path
      rw [← sweep_snd T sense a] at eq ⊢
      exact ih h eq k (forall_mem_cons.mp color).2 (forall_mem_cons.mp more).2 r

end


end Net
end Crown.Frame
