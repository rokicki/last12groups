import Crown.Bay
/-! Add a triangle at the end of a sector, closing it if this is
the last triangle at the center. -/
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

def rimRay (T : Net F) (a : Ray) := T.side (T.side a)
theorem ok.rim (ha : T.ok a) : T.ok (T.rimRay a) := ha.side.side
theorem rim_spin (ha : T.ok a) : T.spin (T.rimRay a) = a.rev := by
  rw [<-rev_side,rimRay,third ha]
theorem rim_snd (T : Net F) (a : Ray) : (T.rimRay a).2=a.2 := by simp [rimRay]
theorem rim_ink (ha : T.ok a) : T.ink (T.rimRay a)=T.ink a :=
  (side_ink ha.side).trans (side_ink ha)

theorem seat_rim (ha : T.ok a) (m : Nat) :
    T.seat (T.rimRay a,m+1) = plus d a.2 (T.ink a) (T.seat (a.rev,m)) := by
  rw [seat_front ha.rim,rim_snd,rim_ink ha,rim_spin ha]

theorem Opened.more (ha : T.ok a) (e : T.ray a k = c)
    (h : T.Opened ((c.rev,m)::(a,k)::L) K P) (u : c ∉ c.rev::a::L.map Prod.fst) :
    T.Opened ((T.rimRay c,m+1)::(T.side c,1)::(a,k+1)::L) (T.stamp c::K) P := by
  have hc : T.ok c := e ▸ ha.adv k
  unfold Opened at *
  simp only [map_cons] at *
  have z := h.rise (a:=T.rimRay c) (b:=T.side c)
    (by rw [Ray.rev_rev];exact u) (by rw [Ray.rev_rev];rfl) (rim_snd _ _) rfl
  rw [seat_rim hc,seat_single,seat_back ha,e]
  have p : T.home (T.rimRay c)=T.home c.rev := next_vertex hc
  refine z.replace (fun f => rfl) ?_
  simp only [flatMap_cons,visits,replicate_succ,p,seat,port,replicate_zero]
  apply perm_iff_count.mpr
  intro x
  simp only [count_append,count_cons,count_nil]
  omega

theorem Opened.endSector (ha : T.ok a) (hb : T.ok b) (e : T.ray a k = c)
    (s : T.spin c=a) (t : T.ray b n₀ = a.rev)
    (h : T.Opened ((c.rev,m)::(a,k)::(b,n₀)::L) K P)
    (u : c ∉ c.rev::a::b::L.map Prod.fst) :
    T.Opened ((T.rimRay c,m+1)::(b,n₀+1)::L) (T.stamp c::K)
      (replicate (k+1) (T.home a) ++ P) := by
  have hc : T.ok c := e ▸ ha.adv k
  have w : T.side c=a.rev := congrArg Ray.rev s
  unfold Opened at *
  simp only [map_cons] at *
  have z := h.fall (a:=T.rimRay c) (l:=T.ink c)
    (by rw [Ray.rev_rev];exact u) (by rw [Ray.rev_rev,cell];exact congrArg (fun y => Tile.mk c (T.rimRay c) y (T.ink c)) w) (rim_snd _ _)
  rw [seat_rim hc,seat_back hb,t,<-w,side_ink hc,side_snd]
  have p : T.home (T.rimRay c)=T.home c.rev := next_vertex hc
  refine z.replace (fun f => rfl) ?_
  simp only [flatMap_cons,visits,replicate_succ,p,seat]
  apply perm_iff_count.mpr
  intro x
  simp only [count_append,count_cons,count_nil]
  omega
end


end Net
end Crown.Frame
