import Crown.PlainCases
/-! A plain-triangle entry seen from each of its corners. -/
namespace Crown.Frame
open List Col
open Class12 (D Row Rows Paint par par_perm Integral Exact roll roll_perm
  Motion Rotates Rotations on_set injective_on map_extends nodup_cons_parts
  row_sub allperm par_point par_map par_xor par_agree)
variable {d : Job} {F : Frame d} {u : F.Names} {P Q : Rows} {r s : Row} {n : Int}

namespace One
open Net (hit)


theorem encode_pos (i : Col) (w : Star) : 0 < encode i w := by
  suffices ∀ n : Nat, 0 < n -> 0 < w.foldl (fun k a => 32*k + number i a.tone) n from
    this 1 (by decide)
  induction w with
  | nil => exact fun _ h => h
  | cons a w ih => intro n h;rw [foldl_cons];apply ih;omega

theorem Corner.change_far (B : Book) (q : Corner) (t : Tone)
    (p : 0 < q.b ∨ 0 < q.c -> t=q.far) :
    B.sees {q with far:=t}=B.sees q ∧ B.single {q with far:=t}=B.single q := by
  by_cases e : 0 < q.b ∨ 0 < q.c
  · rw [p e];exact ⟨rfl,rfl⟩
  have r : Corner.key {q with far:=t} = q.key := by
    simp only [Corner.key,e,↓reduceIte];rfl
  rw [Book.sees,Book.sees,Book.single,Book.single,r]
  exact ⟨rfl,rfl⟩
end One
end Crown.Frame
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

open Crown.Frame.One


def qID (T : Net F) (a : Ray) := cornerID (T.base a) a.2 (T.guest a)
def cornerData (T : Net F) (a : Ray) : Corner :=
  ⟨T.base a,a.2,T.ink a,T.offer (T.rimRay a).rev,T.offer a.rev,
    T.offer (T.spin a),T.qID a,T.qID (T.rimRay a),T.qID (T.side a)⟩

theorem empty_guest (ha : T.ok a) (j : (T.thin a).isEmpty) : (T.guest a).tag ≤ 0 := by
  have s := ha.size
  rw [isEmpty_iff_length_eq_zero,thin_len ha] at j
  simp only [guest,host,role,star_len]
  split
  next h => rw [ite_eq_left h] at j;omega
  split
  next => split <;> decide
  decide

theorem qID_pos (ha : T.ok a) : 0 < T.qID a ↔ T.val a ≤ 6 := by
  rw [qID,cornerID,guest_fan]
  have z := ha.size
  split
  next e =>
    have j := empty_guest ha e
    rw [isEmpty_iff_length_eq_zero,thin_len ha] at e
    split at e <;> omega
  next e =>
    rw [Int.ofNat_eq_natCast]
    have l := encode_pos (T.base a) (opposite3 a.2 (T.thin a))
    rw [isEmpty_iff_length_eq_zero,thin_len ha] at e
    split at e <;> omega

theorem six_qID (ha : T.ok a) (v : T.val a ≠ 4) :
    six (T.qID a) = hit (T.val a) 6 := by
  have k := ha.size
  have l : T.val a = 2*(T.home a).length := rfl
  simp only [six,qID_pos ha,hit];split <;> split <;> omega

namespace Triple
variable (g : T.Triple a b c)
include g

theorem edge_val : T.val a.rev=T.val b := congrArg deg g.neighbor
theorem shade : T.base c=nextCol (!a.2) (T.base a) := (g.angle rfl).ac
theorem rim : T.rimRay a=b := by rw [rimRay,g.2.1,g.2.2.1]

theorem describe : T.cornerData a =
    ⟨T.base a,a.2,T.ink a,T.offer b.rev,T.offer a.rev,T.offer c.rev,
      T.qID a,T.qID b,T.qID c⟩ := by
  rw [cornerData,g.rim,g.side_rev,g.2.1]

theorem describe_next : T.cornerData b=(T.cornerData a).rotate := by
  rw [g.rotate.describe,g.describe,Corner.rotate,g.color,g.same,g.label]

theorem allow (p : T.plain a) :
    T.offer a.rev ∈ allowed (T.base c) (T.ink a) := by
  refine mem_filter.mpr ⟨palette_far g p.1,?_⟩
  have j := free_apart g.first p.1
  rw [offer_plain p,Crown.apart] at j
  exact (Bool.and_eq_true_iff.mp j).1

theorem purchase (B : Book) :
    let k := singleKey (T.base a) a.2 (T.offer a.rev) (T.offer c.rev)
      (T.ink a) (T.qID a) (T.guest a.rev) (T.guest c)
    B.sees k=B.sees (T.cornerData a) ∧ B.single k=B.single (T.cornerData a) := by
  dsimp only [singleKey]
  rw [<-guest_prev g.first.rev,g.before,<-g.color,<-g.shade]
  have u := Corner.change_far B (T.cornerData a) (exterior (T.guest a.rev).fan (T.guest c).fan)
  rw [g.describe] at u ⊢
  dsimp only at u
  have v : 0<T.qID b ∨ 0<T.qID c ->
      exterior (T.guest a.rev).fan (T.guest c).fan = T.offer b.rev := by
    rw [guest_fan,guest_fan,qID_pos g.middle,qID_pos g.last,<-g.edge_val]
    intro h
    apply g.known_outer
    simp only [Bool.and_eq_true,isEmpty_iff_length_eq_zero,thin_len g.first.rev,thin_len g.last]
    have l := g.first.rev.size
    have r := g.last.size
    split <;> split <;> omega
  have w := u v
  unfold qID at *
  rw [<-g.rotate.same,<-g.same] at w ⊢
  exact w
end Triple
end


end Net
end Crown.Frame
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

open Crown.Frame.One


def central (T : Net F) (a : Ray) : Prop := T.plain a ∧ (T.cornerData a).central
def qFee (T : Net F) (B : Book) (a : Ray) := B.single (T.cornerData a)

namespace Triple
variable (g : T.Triple a b c)
include g

theorem center_turn : T.central b ↔ T.central a := by
  unfold central
  rw [g.describe_next,Corner.central_turn]
  exact and_congr_left' ⟨fun k => g.rotate.rotate.plainB (g.rotate.plainB k),g.plainB⟩

attribute [local irreducible] Book.sees Book.single Book.possible Book.query
  Corner.localID Corner.key Corner.check selfValues

theorem plain_bill {B : Book} (t : T.Best) (e : allPlains B)
    (w : ∀ x, T.ok x -> T.plain x -> B.sees (T.cornerData x)) (p : T.plain a) :
    (T.central a -> T.qID a= -1 -> highFee ≤ T.qFee B a) ∧
    (¬T.central a -> 0 ≤ T.qFee B a + T.qFee B b + T.qFee B c) := by
  have y := g.plainB p
  have z := g.rotate.plainB y
  have i := g.allow p
  have j := g.rotate.allow y
  have k := g.rotate.rotate.allow z
  rw [g.shade] at i
  rw [g.label] at j
  rw [g.color,g.rotate.label,g.label,<-g.side_rev] at k
  rw [<-g.rim] at j
  have r : (T.cornerData a).cap := by
    simp only [g.describe,Corner.cap,six_qID g.first p.1.1,six_qID g.middle y.1.1,
      six_qID g.last z.1.1,<-offer_plain p]
    exact g.triangle_test t (by omega)
  have u := w b g.middle y
  have v := w c g.last z
  rw [g.describe_next] at u
  rw [g.rotate.describe_next,g.describe_next] at v
  have h := plain_checked e (w _ g.first p) u v i k j r
  simp only [central,p,true_and,qFee,g.rotate.describe_next,g.describe_next]
  exact h
end Triple
end


end Net
end Crown.Frame
