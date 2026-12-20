import Crown.Foot
/-! Any complete directed tiling can be used for a comparison. -/
namespace Crown.Frame
open List Col
open Class12 (D Row Rows Paint par par_perm Integral Exact roll roll_perm
  Motion Rotates Rotations on_set injective_on map_extends nodup_cons_parts
  row_sub allperm par_point par_map par_xor par_agree)
variable {d : Job} {F : Frame d} {u : F.Names} {P Q : Rows} {r s : Row} {n : Int}

abbrev Rate := Bool -> Ink -> Int
abbrev Account := Rate -> Int
def amount (d : Job) : Rate := fun b s => signed b (entry d s x)
def prime (d : Job) : Rate := fun _ t => (cost d t).1
def second (d : Job) : Rate := fun _ t => (cost d t).2

theorem bill_account :
    account u P Q (amount d) = F.bill u P - F.bill u Q := signed_worth
theorem prime_account :
    account u P Q (prime d) = (price u P Q).1 := count_weight _
theorem second_account :
    account u P Q (second d) = (price u P Q).2 := count_weight _

def Compare (d : Job) (a b : Account) (A B : Rows) : Prop :=
  a (prime d) < b (prime d) ∨ (a (prime d) = b (prime d) ∧
    (a (second d) < b (second d) ∨ (a (second d) = b (second d) ∧ ¬ Ahead A B)))

theorem Compare.trim {a b f g : Account} {A B : Rows}
    (t : Compare d a b A B) (e : ∀ x, a x - b x = f x - g x) :
    Compare d f g A B := by
  have := e (prime d)
  have := e (second d)
  rcases t with t|⟨h,t|⟨z,m⟩⟩
  · exact Or.inl (by omega)
  · exact Or.inr ⟨by omega,Or.inl (by omega)⟩
  · exact Or.inr ⟨by omega,Or.inr ⟨by omega,m⟩⟩

namespace Net
open Tile Loop
variable {T : Net F} {S : Site F} {A : List Tile}

theorem Best.test (t : T.Best) (v : Valid S A) (k : Complete (loops A))
    (w : ledger A (amount d) = T.n) :
    Compare d (account T.u T.P T.Q) (ledger A) T.heap (foot S A) := by
  obtain ⟨P,Q,g⟩ := arrange T.hf v
  have m := g.pair k
  rw [g.prices,bill_account] at w
  have l := t.compare m (w ▸ T.m.nonzero) (tail:=fun i => S.tag (outs i))
    (head:=fun i => S.tag (ins i))
  have h := T.m.small m (w ▸ T.m.nonzero)
  have ce := g.complete k
  have p := fun r e => (g.positive r e).len
  have q := fun r e => (g.negative r e).len
  have f := (g.perm.map S.tag).trans (tag_perm S ce p q g.tags)
  have z : price S.u P Q = price T.u T.P T.Q -> ¬ Ahead T.heap (foot S A) := by
    intro e j
    exact l e (ordered_tags S p q g.tags)
      (ahead_twice ((ahead_perm T.heap_bag f).mp j))
  unfold Compare
  rw [g.prices,g.prices,prime_account,prime_account,second_account,second_account]
  by_cases a : price S.u P Q = price T.u T.P T.Q
  · rw [a]; exact Or.inr ⟨rfl,Or.inr ⟨rfl,z a⟩⟩
  have b : (price S.u P Q).1 ≠ (price T.u T.P T.Q).1 ∨
      (price S.u P Q).2 ≠ (price T.u T.P T.Q).2 := by
    by_cases e : (price S.u P Q).1 = (price T.u T.P T.Q).1
    · exact Or.inr fun u => a (Prod.ext e u)
    · exact Or.inl e
  unfold leCost at h
  omega

end Net
end Crown.Frame
