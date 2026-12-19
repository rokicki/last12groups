import Class12.Cycles

/-!
Euler's lower bound by counting binary colorings. For any coloring X,
store the face sums (omitting the rim). Compare X to a representative
having the same sums, and integrate the difference. Store the resulting
potential in one bit per vertex. We can store one further bit for free
by choosing the potential's additive constant.
-/
namespace Class12
open List

def bits : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => (bits n).map (cons false) ++ (bits n).map (cons true)

theorem bits_len (n : Nat) : (bits n).length = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [bits,ih,Nat.pow_succ,Nat.mul_two]

theorem bits_nd (n : Nat) : (bits n).Nodup := by
  induction n with
  | zero => simp [bits]
  | succ n ih =>
    rw [bits,nodup_append]
    refine ⟨Pairwise.map _ (fun a b h e => h (cons.inj e).2) ih,
      Pairwise.map _ (fun a b h e => h (cons.inj e).2) ih,?_⟩
    intro a ha b hb
    obtain ⟨_,_,rfl⟩ := mem_map.mp ha
    obtain ⟨_,_,rfl⟩ := mem_map.mp hb
    simp

theorem in_bits (n : Nat) (w : List Bool) : w ∈ bits n ↔ w.length = n := by
  induction n generalizing w with
  | zero => simp [bits]
  | succ n ih =>
    cases w with
    | nil => simp [bits]
    | cons b w => cases b <;> simp [bits,ih]

theorem pack (m n : Nat) (R : List Bool → List Bool → Prop)
    (total : ∀ x, x.length = m → ∃ y, y.length = n ∧ R x y)
    (unique : ∀ x x' y, R x y → R x' y → x = x') : m ≤ n := by
  classical
  let decode (y : List Bool) := if h : ∃ x, R x y then h.choose else []
  have sub : bits m ⊆ (bits n).map decode := by
    intro x h
    obtain ⟨y,len,r⟩ := total x ((in_bits _ _).mp h)
    refine mem_map.mpr ⟨y,(in_bits _ _).mpr len,?_⟩
    have ex : ∃ x, R x y := ⟨x,r⟩
    unfold decode
    rw [dite_eq_left ex]
    exact unique _ _ _ ex.choose_spec r
  have lim := (bits_nd m).length_le_of_subset sub
  rw [length_map,bits_len,bits_len] at lim
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp lim

theorem par_flat {P : Rows} {X : Paint} (h : ∀ r ∈ P, par X r = false) :
    par X P.flatten = false := by
  induction P with
  | nil => rfl
  | cons r P ih =>
    rw [forall_mem_cons] at h
    rw [flatten_cons,par_append,h.1,ih h.2,Bool.false_xor]

def code (P Q : Rows) (X : Paint) := (P ++ Q).map (par X)

noncomputable def representative (P Q : Rows) (s : List Bool) : Paint := by
  classical
  exact if h : ∃ X, code P Q X = s then h.choose else fun _ => false

theorem same_code (P Q : Rows) (X : Paint) :
    code P Q (representative P Q (code P Q X)) = code P Q X := by
  have h : ∃ Y, code P Q Y = code P Q X := ⟨X,rfl⟩
  unfold representative
  rw [dite_eq_left h]
  exact h.choose_spec

noncomputable def diff (P Q : Rows) (X : Paint) : Paint :=
  fun e => X e ^^ representative P Q (code P Q X) e

theorem integrate {P Q : Rows} {B : Row} (pair : P.flatten.Perm (B ++ Q.flatten))
    (ex : Exact P (B::Q)) (X : Paint) :
    ∃ V, (∀ p ∈ P, Integral (diff P Q X) V p) ∧
         (∀ q ∈ B::Q, Integral (diff P Q X) V q) := by
  have all (r) (h : r ∈ P ++ Q) : par (diff P Q X) r = false := by
    unfold diff
    rw [par_xor,map_inj_left.mp (same_code P Q X) r h,Bool.xor_self]
  have p : ∀ r ∈ P, par (diff P Q X) r = false := fun r h => all r (mem_append_left _ h)
  have q : ∀ r ∈ Q, par (diff P Q X) r = false := fun r h => all r (mem_append_right _ h)
  have e := par_perm pair (diff P Q X)
  rw [par_flat p,par_append,par_flat q,Bool.xor_false] at e
  exact ex _ p (forall_mem_cons.mpr ⟨e.symm,q⟩)

theorem val_next {p : Motion} {P : Rows} {X V : Paint} (rot : Rotates p P)
    (h : ∀ r ∈ P, Integral X V r) (e : D) (he : e ∈ P.flatten) :
    V (p e) = (V e ^^ X e) := by
  obtain ⟨r,hr,h'⟩ := mem_flatten.mp he
  have k := h r hr
  unfold Integral at k
  rw [← rot r hr,map_map] at k
  exact map_inj_left.mp k e h'

def Potential {P Q : Rows} {B : Row} (r : Rotations P (B::Q)) (X V : Paint) : Prop :=
  ∀ e ∈ P.flatten, V (r.p e) = (V e ^^ diff P Q X e) ∧ V (r.q e) = V (r.p e)

theorem potential {P Q : Rows} {B : Row} (r : Rotations P (B::Q)) (ex : Exact P (B::Q))
    (X : Paint) (a : D) (b : Bool) : ∃ V, Potential r X V ∧ V a = b := by
  obtain ⟨V,hp,hq⟩ := integrate r.pair ex X
  let c := b ^^ V a
  refine ⟨fun d => c ^^ V d,?_,?_⟩
  · intro e he
    dsimp only
    rw [val_next r.pos hp e he,val_next r.neg hq e (r.pair.subset he),Bool.xor_assoc c (V e)]
    exact ⟨rfl,rfl⟩
  · dsimp only [c]
    rw [Bool.xor_assoc,Bool.xor_self,Bool.xor_false]


theorem constant_aux {U : Paint} {b : Bool} {z : Row}
    (h : z.map U ++ [b] = b :: z.map U) : ∀ e ∈ z, U e = b := by
  induction z with
  | nil => simp
  | cons a z ih =>
    rw [map_cons,cons_append,cons.injEq] at h
    exact forall_mem_cons.mpr ⟨h.1,ih (by rw [h.1] at h; exact h.2)⟩

def readBit (U : Paint) (z : Row) := U (z.headD default)

theorem vertex_value {P Q : Rows} {B : Row} {r : Rotations P (B::Q)}
    {X V : Paint} (h : Potential r X V) {z : Row} (hz : z ∈ r.Z) (e) (he : e ∈ z) :
    readBit (V ∘ r.p) z = V (r.p e) := by
  let U : Paint := V ∘ r.p
  have k : (roll z).map U = z.map U := by
    rw [← r.vert z hz,map_map]
    apply map_inj_left.mpr
    intro a ha
    have ha' := r.vertices.subset (row_sub hz ha)
    exact (congrArg V (r.link a ha')).trans (h a ha').2
  cases z with
  | nil => simp at he
  | cons a z =>
    simp only [roll,map_append,map_cons,map_nil] at k
    rcases mem_cons.mp he with rfl|h'
    · rfl
    · exact (constant_aux k _ h').symm

def Encoding {P Q : Rows} {B : Row} (r : Rotations P (B::Q)) (a : D)
    (x y : List Bool) : Prop :=
  ∃ X V : Paint, Potential r X V ∧ x = V a :: P.flatten.map X ∧
    y = code P Q X ++ r.Z.map (readBit (V ∘ r.p))

theorem encoding_total {P Q : Rows} {B : Row} (r : Rotations P (B::Q))
    (ex : Exact P (B::Q)) (a : D) (x : List Bool) (len : x.length = P.flatten.length+1) :
    ∃ y, y.length = P.length + Q.length + r.Z.length ∧ Encoding r a x y := by
  cases x with
  | nil => simp at len
  | cons b x =>
    obtain ⟨X,hx⟩ := map_extends P.flatten x r.distinct (by simpa using len.symm)
    obtain ⟨V,hv,k⟩ := potential r ex X a b
    exact ⟨_,by simp [code,Nat.add_assoc],X,V,hv,by rw [hx,k],rfl⟩

theorem encoding_unique {P Q : Rows} {B : Row} (r : Rotations P (B::Q))
    {a : D} (ha : a ∈ P.flatten) (x x' y : List Bool)
    (left : Encoding r a x y) (right : Encoding r a x' y) : x = x' := by
  obtain ⟨X,V,hx,rfl,rfl⟩ := left
  obtain ⟨Y,W,hy,rfl,eq⟩ := right
  obtain ⟨c,m⟩ := append_inj eq (by simp [code])
  have agree (e) (he : e ∈ P.flatten) : V (r.p e) = W (r.p e) := by
    obtain ⟨z,hz,h⟩ := mem_flatten.mp (r.vertices.symm.subset he)
    exact (vertex_value hx hz e h).symm.trans
      ((map_inj_left.mp m z hz).trans (vertex_value hy hz e h))
  have val (e) (he : e ∈ P.flatten) : V e = W e := by
    obtain ⟨d,hd,rfl⟩ := mem_map.mp (r.pp.symm.subset he)
    exact agree _ hd
  rw [val _ ha]
  apply congrArg (List.cons (W a))
  apply map_inj_left.mpr
  intro e he
  have g := ((hx e he).1.symm.trans (agree e he)).trans (hy e he).1
  unfold diff at g
  rw [c,val _ he,Bool.xor_right_inj,Bool.xor_left_inj] at g
  exact g

/-- |V| - |E| + |F| >= 2, including the distinguished face in |F|. -/
theorem euler {P Q : Rows} {B : Row} (r : Rotations P (B::Q))
    (ex : Exact P (B::Q)) (ne : B ≠ []) :
    P.flatten.length+1 ≤ P.length + Q.length + r.Z.length := by
  obtain ⟨a,l,rfl⟩ := exists_cons_of_ne_nil ne
  have ha : a ∈ P.flatten := r.pair.symm.subset (by simp)
  exact pack _ _ (Encoding r a) (encoding_total r ex a) (encoding_unique r ha)

end Class12
