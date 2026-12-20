import Crown.Fusion

/-! Multiplicities after a split. -/
namespace Crown.Frame
open List Col
open Class12 (D Row Rows Paint par par_perm Integral Exact roll roll_perm
  Motion Rotates Rotations on_set injective_on map_extends nodup_cons_parts
  row_sub allperm par_point par_map par_xor par_agree)
variable {d : Job} {F : Frame d} {u : F.Names} {P Q : Rows} {r s : Row} {n : Int}

namespace Net
variable {T : Net F} {i j : D}
variable {a b c : Ray}

open Tile Loop
variable {A B : List Tile} {t : Tile}
variable {X V : Paint} {π : Ray -> Ray}

variable {L M : Loop} {k : Nat} {U : Net F}

namespace Sector
variable (g : T.Sector a b L)
include g

theorem center_far : T.home a ≠ T.home b.rev :=
  g.same.symm ▸ distinct_base g.right

theorem names_nd : [T.home a,T.home a.rev,T.home b.rev,[]].Nodup := by
  simp [distinct_base g.left,g.center_far,g.far,g.left.ne_empty,g.left.rev.ne_empty,
    g.right.rev.ne_empty]

theorem other_count (r : Row) (h : r ∉ [T.home a,T.home a.rev,T.home b.rev,[]]) :
    T.heap.count r = (splitNames T a b L).count r := by
  obtain ⟨P,t,k⟩ := g.partition
  simp only [mem_cons,not_mem_nil,or_false,not_or] at h
  rw [t.count_eq,k.count_eq,count_append,count_append,absent h.1,absent h.2.2.2,
    retained h.2.1 h.2.2.1]

theorem four_counts :
    (splitNames T a b L).count (T.home a) = T.val a - (a::L).length ∧
    (splitNames T a b L).count (T.home a.rev) = T.val a.rev + T.val b.rev ∧
    (splitNames T a b L).count (T.home b.rev) = 0 ∧
    (splitNames T a b L).count [] = (a::L).length := by
  obtain ⟨P,t,k⟩ := g.partition
  have x := t.count_eq (T.home a)
  have y := t.count_eq (T.home a.rev)
  have z := t.count_eq (T.home b.rev)
  have u := t.count_eq []
  have m := distinct_base g.left
  have v := g.center_far
  have l := g.left.ne_empty
  have a1 := g.left.rev.ne_empty
  have b1 := g.right.rev.ne_empty
  rw [heap_count g.left.here.1,count_append,count_replicate_self] at x
  rw [heap_count g.left.rev.here.1,count_append,absent m.symm] at y
  rw [heap_count g.right.rev.here.1,count_append,absent v.symm] at z
  rw [count_eq_zero.mpr T.empty_tag,count_append,absent l.symm] at u
  simp only [k.count_eq,count_append,absent l,absent a1,absent b1,count_replicate_self,
    retained m v,combined g.far,unused_name g.far,retained a1.symm b1.symm,val,true_and]
  omega

theorem ends_low (t : T.Changed U (exchange a b)) (h : c ∈ a::L) :
    U.val c ≤ (a::L).length := by
  have k := g.bound t (g.inside _ h).1
  rwa [name,ite_eq_left h,g.four_counts.2.2.2] at k

theorem interior (t : T.Changed U (exchange a b)) (h : c ∈ L) :
    U.val c.rev ≤ T.val c.rev := by
  have v := mem_cons_of_mem a h
  obtain ⟨p,w⟩ := g.inside _ v
  have x := other_end p g.left w (fun e => (nodup_cons.mp g.nd).1 (e ▸ h))
  have y := other_end p g.right (w.trans g.same) (fun e => g.out (e ▸ v))
  have z : T.home c.rev ≠ T.home a := fun t => (distinct_base p).symm (t.trans w.symm)
  have off : c.rev ∉ a::L := fun e => z (g.inside _ e).2
  have k := g.bound t p.rev
  have u : T.home c.rev ∉ [T.home a,T.home a.rev,T.home b.rev,[]] := by
    simp [x,y,z,p.rev.ne_empty]
  rwa [name,ite_eq_right off,merge,ite_eq_right y,<-g.other_count _ u,
    heap_count p.rev.here.1] at k

theorem four_clear (t : T.Changed U (exchange a b)) (n : (a::L).length = 4)
    (h : c ∈ L) : T.val c.rev ≠ 4 := by
  have p := (g.same_ok t).mpr (g.inside _ (mem_cons_of_mem _ h)).1
  have v := g.ends_low t (mem_cons_of_mem _ h)
  have m := g.interior t h
  have := p.size
  have := p.rev.size
  intro e
  exact no_two p (by omega) (by omega)

end Sector

end Net
end Crown.Frame
