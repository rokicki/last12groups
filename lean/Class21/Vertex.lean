import Class21.Pay
import Class21.Packed

/-!
Each triple of successive tags has a rank and a table of potentials,
indexed by residue and by lower ranks. At a vertex choose its least
rank and use the incoming level there as origin. The extra charge 16
is collected at least once. The last rank consists of two alternating
pairs, treated separately.
-/
namespace Class21
open List
open Class12 (roll roll_perm permNat)
variable {T : Type}

def sumAt (f : T → Nat) (z : List T) := (z.map f).sum
theorem sum_add (z : List T) (f g : T → Nat) :
    sumAt (fun x => f x + g x) z = sumAt f z + sumAt g z := by
  unfold sumAt
  induction z with
  | nil => rfl
  | cons x z ih => simp only [map_cons,sum_cons,ih]; omega

theorem sum_const (z : List T) (n : Nat) :
    sumAt (fun _ => n) z = n*z.length := by
  unfold sumAt
  induction z <;> simp [*,Nat.mul_succ,Nat.add_comm]

theorem sum_bound (z : List T) (f g : T → Nat) (h : ∀ x ∈ z, f x ≤ g x) :
    sumAt f z ≤ sumAt g z := by
  unfold sumAt
  induction z with
  | nil => exact Nat.le_refl _
  | cons x z ih =>
    rw [forall_mem_cons] at h
    exact Nat.add_le_add h.1 (ih h.2)

theorem sum_mem {x : T} {z : List T} (f : T → Nat) (h : x ∈ z) :
    f x ≤ sumAt f z := by
  obtain ⟨s,t,rfl⟩ := mem_iff_append.mp h
  simp [sumAt]; omega

theorem sum_reindex {z : List T} {p : T → T} (h : (z.map p).Perm z) (f : T → Nat) :
    sumAt (fun x => f (p x)) z = sumAt f z := by
  change ((z.map (f ∘ p)).sum) = _
  rw [← map_map]
  exact permNat h f

theorem const_cycle {B : Type} {z : List T} {p : T → T} (rot : z.map p = roll z)
    (f : T → B) (m : ∀ x, f (p x) = f x) :
    ∀ x ∈ z, ∀ y ∈ z, f x = f y := by
  have e : roll (z.map f) = z.map f := by
    rw [Class12.roll_map,← rot,map_map]
    exact map_inj_left.mpr (fun a _ => m a)
  suffices g : ∀ x ∈ z.map f, ∀ y ∈ z.map f, x=y by
    exact fun _ h _ k => g _ (mem_map_of_mem h) _ (mem_map_of_mem k)
  generalize z.map f = l at e ⊢
  cases l with
  | nil => simp
  | cons a t =>
    have h : ∀ x ∈ t, x=a := by
      change t ++ [a] = a::t at e
      induction t with
      | nil => simp
      | cons b t ih =>
        rw [cons_append,cons.injEq] at e
        have m := e.1
        subst b
        exact forall_mem_cons.mpr ⟨rfl,ih e.2⟩
    have g : ∀ x ∈ a::t, x=a := forall_mem_cons.mpr ⟨rfl,h⟩
    exact fun x hx y hy => (g _ hx).trans (g _ hy).symm

structure RowData where
  rank : Nat
  dist : I → Nat
abbrev Data := Tag → Tag → Tag → RowData
def topRank : Nat := 127
def RowData.val (x : RowData) (k : Nat) (s : I) := Packed.take5 (x.dist s) k

def transfer (x y : RowData) (a l i b : Tag) (w : Nat) : Prop :=
  x.rank ≤ topRank ∧ w ≤ 32 ∧
  (∀ s : I, Packed.check (min topRank (min x.rank y.rank + 1))
    (x.dist s) (y.dist (s+turn i)) w = true) ∧
  (x.rank < topRank → x.rank ≤ y.rank →
     16+x.val x.rank 0 ≤ w + y.val x.rank (turn i)) ∧
  (x.rank=topRank → y.rank=topRank → 4 ≤ w ∧ i ≠ b ∧ a=i ∧ l=b)

structure VertexProof (w : Prices) (data : Data) : Prop where
  check : ∀ a l i b, linked a l → linked l i → linked i b →
    transfer (data a l i) (data l i b) a l i b (w.V a l i b)

namespace Surface
variable (r : Surface T) (w : Prices) (data : Data)

noncomputable def stats (x : T) := data (r.nbr (r.R x)) (r.nbr x) (r.tag x)

theorem transition (vp : VertexProof w data) {x : T} (h : r.Live x) :
    transfer (r.stats data x) (r.stats data (r.U x)) (r.nbr (r.R x)) (r.nbr x)
      (r.tag x) (r.tag (r.U x)) (r.cost w x) := by
  have v := vp.check (r.nbr (r.R x)) (r.nbr x) (r.tag x) (r.tag (r.U x))
    (r.meets (r.liveR h)) (r.meets h) (r.compat h)
  rw [r.cost_live w h]
  simpa only [stats,nbr,r.RU] using v

theorem top (vp : VertexProof w data) {z : List T} (rot : z.map r.U = roll z)
    (ne : z ≠ []) (live : ∀ x ∈ z, r.Live x)
    (last : ∀ x ∈ z, (r.stats data x).rank = topRank) :
    16 ≤ sumAt (r.cost w) z := by
  have rule (x) (hx : x ∈ z) :
      4 ≤ r.cost w x ∧ r.tag x ≠ r.tag (r.U x) ∧ r.nbr x = r.tag (r.U x) := by
    have nx : r.U x ∈ z := (roll_perm z).subset (rot ▸ mem_map_of_mem hx)
    have g := (r.transition w data vp (live x hx)).2.2.2.2 (last _ hx) (last _ nx)
    exact ⟨g.1,g.2.1,g.2.2.2⟩
  have bd := sum_bound z (fun _ => 4) (r.cost w) (fun x hx => (rule x hx).1)
  rw [sum_const] at bd
  apply Nat.le_trans _ bd
  obtain _|⟨a,_|⟨b,_|⟨c,_|⟨d,l⟩⟩⟩⟩ := z
  · contradiction
  · have p : r.U a = a := (cons.inj rot).1
    exact (r.no_one _ p).elim
  · simp [roll] at rot
    have y := (r.small_iff a).mpr (by rw [rot.1,rot.2])
    have g : r.small a = false := live _ (by simp)
    simp [g] at y
  · simp [roll] at rot
    have k := (rule a (by simp)).2.2
    have j := (rule b (by simp)).2.1
    have m : r.R a = c := by rw [← rot.2.2,r.RU]
    rw [nbr,m,rot.1] at k
    rw [rot.2.1] at j
    exact (j k.symm).elim
  · simp; omega

theorem ranked (vp : VertexProof w data) {z : List T} (rot : z.map r.U = roll z)
    (ne : z ≠ []) (live : ∀ x ∈ z, r.Live x) :
    16 ≤ sumAt (r.cost w) z := by
  let rank (x : T) := (r.stats data x).rank
  have e : z.map rank ≠ [] := fun h => ne (map_eq_nil_iff.mp h)
  let k := (z.map rank).min e
  obtain ⟨a,ha,he⟩ := mem_map.mp (min_mem e)
  change rank a = k at he
  have low (x) (hx : x ∈ z) : k ≤ rank x := min_le_of_mem (mem_map_of_mem hx)
  by_cases small : k < topRank
  case neg =>
    apply r.top w data vp rot ne live
    intro x hx
    have q : k ≤ (r.stats data x).rank := low x hx
    have p := (r.transition w data vp (live x hx)).1
    omega
  let rem (x : T) := r.lev x - r.lev a
  let pot (x : T) := (r.stats data x).val k (rem x)
  let flag (x : T) := if rank x = k ∧ rem x = 0 then 16 else 0
  have eq (x) (hx : x ∈ z) : rem (r.U x) = rem x + turn (r.tag x) := by
    unfold rem
    rw [r.level (live x hx)]
    exact (by decide : ∀ i j l : I, i + j - l = i - l + j) _ _ _
  have pp : (z.map r.U).Perm z := rot.symm ▸ roll_perm z
  have rel (x) (hx : x ∈ z) : flag x + pot x ≤ r.cost w x + pot (r.U x) := by
    have h := r.transition w data vp (live x hx)
    have l : k ≤ (r.stats data x).rank := low _ hx
    have m : k ≤ (r.stats data (r.U x)).rank := low _ (pp.subset (mem_map_of_mem hx))
    unfold flag pot
    rw [eq x hx]
    split
    · rename_i p
      have g : (r.stats data x).rank = k := p.1
      have b := h.2.2.2.1 (by omega) (by omega)
      rw [g] at b
      rw [p.2,show (0 : I) + turn (r.tag x) = turn (r.tag x) from
        (by decide : ∀ i : I, 0 + i = i) _]
      exact b
    · rw [Nat.zero_add]
      exact Packed.check_sound h.2.1 (h.2.2.1 (rem x)) _ (by omega)
  have b := sum_bound z (fun x => flag x + pot x) (fun x => r.cost w x + pot (r.U x)) rel
  rw [sum_add,sum_add,sum_reindex pp] at b
  have f := sum_mem flag ha
  have c : rem a = 0 := (by decide : ∀ i : I, i-i = 0) _
  simp only [flag,he,c,and_self,ite_true] at f
  change 16 ≤ sumAt flag z at f
  omega

theorem vertex_ok (vp : VertexProof w data) (z : List T) (hz : z ∈ r.Z) :
    16 ≤ sumAt (r.cost w) z := by
  have rot : z.map r.U = roll z := r.vertex _ hz
  have ne := r.ne z hz
  obtain ⟨a,ha⟩ := exists_mem_of_ne_nil z ne
  have eq := const_cycle rot r.small r.small_U _ ha
  cases e : r.small a
  · exact r.ranked w data vp rot ne (fun _ h => (eq _ h).symm.trans e)
  · have m := sum_bound z (fun _ => 8) (r.cost w) (fun x hx => by
      have g := (eq _ hx).symm.trans e
      simp [cost,g])
    rw [sum_const] at m
    apply Nat.le_trans _ m
    obtain _|⟨b,_|⟨c,t⟩⟩ := z
    · contradiction
    · exact (r.no_one b (cons.inj rot).1).elim
    · simp; omega

theorem total_vertices (vp : VertexProof w data) :
    16*r.Z.length ≤ sumAt (r.cost w) r.Z.flatten := by
  have h := r.vertex_ok w data vp
  generalize r.Z = Z at h ⊢
  induction Z with
  | nil => exact Nat.le_refl _
  | cons z Z ih =>
    rw [forall_mem_cons] at h
    have a := ih h.2
    rw [length_cons,flatten_cons]
    unfold sumAt at *
    rw [map_append,sum_append]
    omega

end Surface
end Class21
