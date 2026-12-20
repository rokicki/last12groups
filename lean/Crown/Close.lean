import Crown.Scoop
/-! Complete the fan at one boundary occurrence. -/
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

def off (T : Net F) (a : Ray) (L : List Bay) := ∀ x ∈ L, T.home x.1 ≠ T.home a

theorem off_cons {x : Bay} : T.off a (x::L) ↔ T.home x.1 ≠ T.home a ∧ T.off a L :=
  forall_mem_cons

theorem off_app : T.off a (L++M) ↔ T.off a L ∧ T.off a M := by
  exact forall_mem_append

theorem disjoint_base (ha : T.ok a) : T.home a.rev ≠ T.home a :=
  fun e => T.base_ne _ (same_origin ha ha.rev e.symm)

theorem new_off (ha : T.ok a) (e : T.ray a k = c) : T.home (T.rimRay c) ≠ T.home a := by
  subst c
  rw [rimRay,next_vertex (ha.adv k)]
  exact fun h => disjoint_base (ha.adv k) (h.trans (ha.loc k).symm)

theorem next_free (ha : T.ok a) (e : T.ray a k = c) (l : 0 < k) (y : k < T.val a)
    (p : T.off a L) : c ∉ c.rev::a::L.map Prod.fst := by
  have hc : T.ok c := e ▸ ha.adv k
  have g : T.home c = T.home a := e ▸ ha.loc k
  simp only [mem_cons]
  rintro (h|rfl|h)
  · exact disjoint_base hc (congrArg T.home h.symm)
  · have u := ha.returns l e;omega
  obtain ⟨x,m,rfl⟩ := mem_map.mp h
  exact p x m g

def middle (T : Net F) (c : Ray) (m : Nat) : List Bay :=
  (walk T.spin c m).map (fun x => (T.rimRay x,2))

def takeStamps (T : Net F) (c : Ray) (m : Nat) :=
  ((walk T.spin c m).map T.stamp).reverse

theorem Opened.close (ha : T.ok a) (hb : T.ok b) (e : T.ray a k = c)
    (l : 0 < k) (len : k+(j₀+1)=T.val a) (t : T.ray b n₀ = a.rev)
    (h : T.Opened ((c.rev,m)::(a,k)::(b,n₀)::L) K P)
    (p : T.off a ((b,n₀)::L)) :
    T.Opened ((T.rimRay c,m+1)::(T.middle (T.spin c) j₀ ++ (b,n₀+1)::L))
      (T.takeStamps c (j₀+1) ++ K) (replicate (T.val a) (T.home a) ++ P) := by
  induction j₀ generalizing k c m K L with
  | zero =>
    have z : T.spin c=a := by
      rw [<-e];exact (show T.ray a (k+1)=a by rw [len,ha.read.2])
    rw [<-len]
    exact h.endSector ha hb e z t (next_free ha e l (by omega) p)
  | succ j ih =>
    have y := (h.more ha e (next_free ha e l (by omega) p)).turn1
    let H := (T.rimRay c,m+1)
    have q : T.off a ((b,n₀)::(L ++ [H])) := by
      rw [off_cons] at p
      rw [off_cons,off_app,off_cons]
      exact ⟨p.1,⟨p.2,new_off ha e,by simp [off]⟩⟩
    have k0 : T.ray a (k+1) = T.spin c := congrArg T.spin e
    have w := ih k0 (by omega) (by omega) y q
    have z := Opened.turn (L:=(T.rimRay (T.spin c),2)::(T.middle (T.spin (T.spin c)) j ++
      (b,n₀+1)::L)) (M:=[H]) (by simpa only [cons_append,append_assoc] using! w :
        T.Opened (((T.rimRay (T.spin c),2)::(T.middle (T.spin (T.spin c)) j ++
        (b,n₀+1)::L)) ++ [H]) _ _)
    simp only [takeStamps,walk.eq_2 T.spin c,map_cons,reverse_cons,append_assoc,
      singleton_append] at *
    exact z
end


end Net
end Crown.Frame
