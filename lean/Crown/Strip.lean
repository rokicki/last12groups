import Crown.Close
/-! Rim rays after a fan has been opened. -/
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

open Tile Loop
variable {L M : List Bay} {m n₀ k i₀ j₀ : Nat} {K : List Stamp}

def tip (T : Net F) (a : Ray) (k : Nat) := T.rimRay (T.ray a k)

def strip (T : Net F) (a : Ray) (i m : Nat) :=
  T.middle (T.ray a i) m

theorem strip_nil (T : Net F) (a : Ray) (i : Nat) : T.strip a i 0=[] := rfl

theorem strip_cons (T : Net F) (a : Ray) (i n : Nat) :
    T.strip a i (n+1) = (T.tip a i,2)::T.strip a (i+1) n := rfl

theorem strip_last (T : Net F) (a : Ray) (i n : Nat) :
    T.strip a i (n+1) = T.strip a i n ++ [(T.tip a (i+n),2)] := by
  rw [strip,middle,walk_add,map_append]
  simp only [tip,strip,middle,ray,advance_add]
  rfl

theorem strip_in {q : Bay} :
    q ∈ T.strip a i₀ m ↔ ∃ j, i₀ ≤ j ∧ j < i₀+m ∧ (T.tip a j,2)=q := by
  rw [strip,middle,mem_map]
  constructor
  · rintro ⟨x,p,rfl⟩
    obtain ⟨j,h,rfl⟩ := walk_in.mp p
    refine ⟨i₀+j,by omega,by omega,?_⟩
    rw [tip,ray,advance_add]
  · rintro ⟨j,h,t,rfl⟩
    refine ⟨_,walk_in.mpr ⟨j-i₀,by omega,rfl⟩,?_⟩
    rw [tip,ray,<-advance_add,Nat.add_sub_of_le h]

theorem ok.tip (ha : T.ok a) (j : Nat) : T.ok (T.tip a j) := (ha.adv j).rim

theorem tip_home (ha : T.ok a) (k : Nat) :
    T.home (T.tip a k)=T.home (T.ray a k).rev := next_vertex (ha.adv k)

theorem tip_inj (ha : T.ok a) (l : k < T.val a) (m : j₀ < T.val a)
    (e : T.home (T.tip a k)=T.home (T.tip a j₀)) : k = j₀ := by
  rw [tip_home ha,tip_home ha] at e
  exact ha.ident l m (determined (ha.adv k) (ha.adv j₀)
    ((ha.loc k).trans (ha.loc _).symm) e)

theorem tip_distinct (ha : T.ok a) (k : Nat) : T.home (T.tip a k) ≠ T.home a :=
  new_off ha rfl

theorem tip_spin (ha : T.ok a) (k : Nat) :
    T.spin (T.tip a k)=(T.ray a k).rev := rim_spin (ha.adv k)

theorem tip_two (ha : T.ok a) (k : Nat) :
    T.ray (T.tip a (k+1)) 2 = (T.tip a k).rev := by
  change T.spin (T.spin (T.tip a (k+1))) = _
  rw [tip_spin ha]
  change T.spin (T.side (T.ray a k)) = (T.side (T.side _)).rev
  rw [rev_side]

theorem tip_last (ha : T.ok a) (v : k+1=T.val a) : T.tip a k = T.cap a := by
  have q : T.spin (T.ray a k) = a := by
    change T.ray a (k+1) = a;rw [v,ha.read.2]
  rw [tip,rimRay,cap]
  exact congrArg T.side (congrArg Ray.rev q)

theorem tip_head (ha : T.ok a) : T.home (T.tip a 1) = T.home (T.side a) :=
  tip_home ha 1

theorem tip_zero (g : T.Triple a b c) : T.tip a 0=b := by
  change T.side (T.side a) = b;rw [g.2.1,g.2.2.1]

theorem strip_off (ha : T.ok a) (k : Nat) (h : k < i₀ ∨ i₀ + m ≤ k)
    (l : k < T.val a) (r : i₀ + m ≤ T.val a) :
    T.off (T.tip a k) (T.strip a i₀ m) := by
  intro q u
  obtain ⟨j,p,t,rfl⟩ := strip_in.mp u
  intro e
  have y := tip_inj ha (by omega : j < T.val a) l e
  omega
end


end Net
end Crown.Frame
