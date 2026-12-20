import Five.Splitting
/-! Certify a list of representatives of the small stars. At each
center one may choose the starting spoke and the sense together. -/
namespace Crown.Frame.Sight
open List Col
variable {α : Type} {u v : Nat} {c : Col} {s t : Tone}

open Class12 (roll)

abbrev Basis := Std.HashSet Star

def chooses (C : Basis) (i : Col) (w : Star) : Bool :=
  (range (w.length/2)).any fun k =>
    let z := advance roll w (2*k)
    C.contains (restar (inv i) true z) || C.contains (restar (inv i) false z)

def forward (n : Nat) := n%2 == 0

def uncut (i : Col) (w : Star) : Bool :=
  (range w.length).all fun k => allowed i (forward k) (advance roll w k) []

def covers (C : Basis) (i : Col) (n : Nat) :=
  (stars .C5 i true n).all fun w => chooses C i w || !uncut i w

def complete (C : Basis) :=
  colors.all fun i => [4,6,8,10].all (covers C i)

end Crown.Frame.Sight

namespace Crown.Frame
open List Col
open Class12 (D Row Rows Paint par par_perm Integral Exact roll roll_perm
  Motion Rotates Rotations on_set injective_on map_extends nodup_cons_parts
  row_sub allperm par_point par_map par_xor par_agree)
variable {F : Frame .C5} {u : F.Names} {P Q : Rows} {r s : Row} {n : Int}

namespace Net
variable {T : Net F} {i j : D}
variable {a b c : Ray}

noncomputable section
open Classical

open Sight
variable {i0 : Col}
variable {sense : Bool} {axis : Col}

variable {k : Nat} {w : List Nat}

theorem displaced (ha : T.ok a) (k : Nat) :
    T.star (T.ray a k) = advance roll (T.star a) k := by
  induction k with
  | zero => rfl
  | succ n ih =>
    change T.star (T.spin (T.ray a n)) = roll _
    rw [spin_star (ha.adv n),ih]

theorem direct_ray (_ha : T.ok a) (e : a.2=true) (k : Nat) :
    (T.ray a k).2 = forward k := by
  have h := sign_even T a (k/2)
  have p : k = 2*(k/2) ∨ k = 2*(k/2)+1 := by omega
  rcases p with p|p
  · exact (congrArg (fun n => (T.ray a n).2) p).trans
      (h.trans (e.trans (by simp [forward,show k%2=0 by omega])))
  · rw [show T.ray a k=T.spin (T.ray a (2*(k/2))) by
      exact congrArg (T.ray a) p,spin_snd,h,e,forward]
    simp [show k%2=1 by omega]

theorem no_cut (t : T.Best) (ha : T.ok a) (e : a.2=true) :
    uncut (T.base a) (T.star a) := by
  apply all_eq_true.mpr
  intro j _
  have b := ha.adv j
  have z := permitted (w:=[]) t b (fun _ _ => Or.inl rfl)
  rw [direct_ray ha e,same_origin b ha (ha.loc j),displaced ha] at z
  exact z

def AtBasis (T : Net F) (C : Basis) (sense : Bool) (a : Ray) :=
  T.ok a ∧ a.2=true ∧ T.viewStar (T.base a) sense a ∈ C

theorem anchor_pos {C : Basis} (g : complete C) (t : T.Best)
    (ha : T.ok a) (e : a.2=true) (v : T.val a ≤ 10) :
    ∃ b dir, T.home b=T.home a ∧ T.AtBasis C dir b := by
  have l : T.val a ∈ [4,6,8,10] := by
    have k := even_val ha
    unfold even4 at k
    simp;omega
  have z := star_mem ha (by simp;omega)
  rw [e] at z
  have x0 := pass_case (p:=fun i => [4,6,8,10].all (covers C i)) g (in_colors (T.base a))
  have x1 := pass_case x0 l
  unfold covers at x1
  have f := pass_case x1 z
  have c : chooses C (T.base a) (T.star a) := by
    simpa only [no_cut t ha e,Bool.not_true,Bool.or_false] using f
  obtain ⟨j,_,hj⟩ := any_eq_true.mp c
  let b := T.ray a (2*j)
  have hb := ha.adv (2*j)
  have h : b.2=true := (sign_even _ _ _).trans e
  have ok (dir) (k : C.contains (restar (inv (T.base a)) dir
      (advance roll (T.star a) (2*j)))) : T.AtBasis C dir b := by
    refine ⟨hb,h,?_⟩
    rw [← displaced ha,← same_origin hb ha (ha.loc (2*j)),restar_view hb] at k
    exact k
  exact (Bool.or_eq_true _ _).mp hj |>.elim
    (fun k => ⟨_,_,ha.loc _,ok true k⟩) (fun k => ⟨_,_,ha.loc _,ok false k⟩)

theorem anchor {C : Basis} (g : complete C) (t : T.Best)
    (ha : T.ok a) (v : T.val a ≤ 10) :
    ∃ b dir, T.home b=T.home a ∧ T.AtBasis C dir b := by
  by_cases h : a.2=true
  · exact anchor_pos g t ha h v
  obtain ⟨b,y,e,k⟩ := anchor_pos g t ha.spin (by simp [h]) (by rw [spin_val ha];exact v)
  exact ⟨b,y,e.trans (spin_home ha),k⟩

end


end Net
end Crown.Frame
