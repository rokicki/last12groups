import Crown.Faces

/-! The first two comparisons depend only on the labels.
For class 1 minimize zeros then area. For class 5 minimize area then
the number of nonzero labels. -/
namespace Crown.Frame
open List Col
open Class12 (D Row Rows Paint par par_perm Integral Exact roll roll_perm
  Motion Rotates Rotations on_set injective_on map_extends nodup_cons_parts
  row_sub allperm par_point par_map par_xor par_agree)
variable {d : Job} {F : Frame d} {u : F.Names} {P Q : Rows} {r s : Row} {n : Int}


def cost (d : Job) (t : Ink) : Prod Nat Nat :=
  match d,t with
  | .C1,.o => (1,1)
  | .C1,_ => (0,1)
  | .C5,.o => (1,0)
  | .C5,_ => (1,1)

def leCost (a b : Prod Nat Nat) : Prop :=
  a.1 < b.1 ∨ a.1=b.1 ∧ a.2 <= b.2

noncomputable def weight (u : F.Names) (c : Ink -> Nat) (P : Rows) :=
  (P.map (fun r => c (F.label (r.map u)))).sum

noncomputable def weight2 (u : F.Names) (c : Ink -> Nat) (P Q : Rows) :=
  weight u c P + weight u c Q

noncomputable def price (u : F.Names) (P Q : Rows) :=
  (weight2 u (fun s => (cost d s).1) P Q,weight2 u (fun s => (cost d s).2) P Q)

theorem price_has (h : (price u P Q).1 = 0) (k : (price u P Q).2 = 0) :
    P=[] ∧ Q=[] := by
  have f (a : Rows) :
      a.length <= weight u (fun s => (cost d s).1) a + weight u (fun s => (cost d s).2) a := by
    induction a with
    | nil => exact Nat.le_refl _
    | cons r a ih =>
      have b : forall s, 1 <= (cost d s).1 + (cost d s).2 := by
        intro s
        cases d <;> cases s <;> decide
      have t := b (F.label (r.map u))
      simp only [weight,map_cons,sum_cons,length_cons] at ih ⊢
      omega
  have p := f P
  have q := f Q
  simp only [price,weight2] at h k
  rw [<- length_eq_zero_iff,<- length_eq_zero_iff (l:=Q)]
  omega

structure Minimal (u : F.Names) (P Q : Rows) (n : Int) : Prop extends F.MapPair u P Q n where
  nonzero : n ≠ 0
  small : ∀ {v : F.Names} {A B j}, F.MapPair v A B j -> j ≠ 0 ->
    leCost (price u P Q) (price v A B)

theorem bill_perm (p : P.Perm Q) (u : F.Names) : F.bill u P = F.bill u Q := by
  induction p with
  | nil => rfl
  | cons x _ ih => simp [bill] at *; exact ih
  | swap x y l => simp [bill,Int.add_left_comm]
  | trans _ _ h g => exact h.trans g

theorem weight_perm (p : P.Perm Q) (u : F.Names) (c : Ink -> Nat) :
    weight u c P = weight u c Q := by
  induction p with
  | nil => rfl
  | cons x _ ih => simp [weight] at *; exact ih
  | swap x y l => simp [weight,Nat.add_left_comm]
  | trans _ _ h g => exact h.trans g

theorem price_perm {A B : Rows} (p : P.Perm A) (q : Q.Perm B) :
    price u P Q = price u A B := by
  simp only [price,weight2,weight_perm p,weight_perm q]

theorem MapPair.reorder {A B : Rows} (M : F.MapPair u P Q n)
    (p : P.Perm A) (q : Q.Perm B) : F.MapPair u A B n :=
  ⟨(allperm p).mp M.pos,(allperm q).mp M.neg,
    p.flatten.symm.trans (M.pair.trans q.flatten),
    p.flatten.nodup_iff.mp M.distinct,M.plan.reorder p q,
    by rw [<-bill_perm p,<-bill_perm q,M.value]⟩

theorem Minimal.reorder {A B : Rows} (M : Minimal u P Q n)
    (p : P.Perm A) (q : Q.Perm B) : Minimal u A B n :=
  ⟨M.toMapPair.reorder p q,M.nonzero,by
    rw [<-price_perm p q]
    exact M.small⟩
end Crown.Frame
