import Crown.Mark
/-! A marked boundary position with two or three old corners can
be filled without any hypothesis on the rest of the rim. -/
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

def Solo (T : Net F) (L : List Bay) :=
  ∀ r, deg r = 4 -> (T.names L).count r ≤ 1

theorem Solo.turn (h : T.Solo (L++M)) : T.Solo (M++L) := by
  intro r e
  have k := h _ e
  rw [names,map_append,count_append,Nat.add_comm] at k
  rwa [names,map_append,count_append]

theorem Solo.off (h : T.Solo ((c,m)::(a,k)::L)) (v : T.val a = 4) : T.off a L := by
  have g := h _ v
  simp only [names,map_cons,count_cons,beq_self_eq_true,↓reduceIte] at g
  rw [off_iff,<-count_eq_zero,names]
  omega

theorem through_ok {x y : Bay} (h : through T.Linked x L y) : T.ok x.1 := by
  cases L
  · exact h.1
  · exact h.1.1

theorem Opened.extend (h : T.Opened ((c,m)::(a,k)::(b,n₀)::L) K P)
    (w : Round T.Linked ((c,m)::(a,k)::(b,n₀)::L))
    (s : T.Solo ((c,m)::(a,k)::(b,n₀)::L))
    (v : T.val a = 4) (l : 0 < k) (e : k+(j₀+1)=4) :
    T.Opened ((T.rimRay c.rev,m+1)::(T.middle (T.spin c.rev) j₀ ++ (b,n₀+1)::L))
      (T.takeStamps c.rev (j₀+1) ++ K) (T.filled a ++ P) := by
  rw [round_cons,through_cons,through_cons] at w
  have ha : T.ok a := w.2.1.1
  have hb : T.ok b := through_ok w.2.2
  exact Opened.close (m:=m) (K:=K) (L:=L) ha hb w.1.2 l (e.trans v.symm)
    w.2.1.2 (by rw [Ray.rev_rev];exact h) (s.off v)
end


end Net
end Crown.Frame
