import Crown.Rewire
/-! Recovering rotations and labels after changing a pairing. -/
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

structure Changed (T U : Net F) (π : Ray -> Ray) : Prop where
  data : U.u = T.u
  positive : U.P = newRows π true T.P
  negative : U.Q = newRows π false T.Q
  direction : ∀ a, (π a).2 = a.2

namespace Changed
variable (g : T.Changed U π)
include g
theorem words : loops U.collection = (loops T.collection).map (List.map π) := by
  rw [arranged_loops,arranged_loops,g.positive,g.negative]
  exact new_faces T g.direction

theorem sectors : U.shifted id = T.shifted π := by
  rw [shifted,<-arranged_loops,g.words,arranged_loops]
  simp [shifted]

theorem transport (ha : T.ok a) : U.side (π a) = π (T.side a) := by
  have m : a ∈ (loops T.collection).flatten := by
    rw [arranged_loops]
    exact (faces_net T).symm.subset (in_rays.mpr ha)
  obtain ⟨l,v,w⟩ := mem_flatten.mp m
  obtain ⟨t,k,rfl⟩ := mem_map.mp v
  have p : t.loop.map π ∈ loops U.collection := by rw [g.words];exact mem_map_of_mem (mem_map_of_mem k)
  obtain ⟨t',u,l⟩ := mem_map.mp p
  have x := T.originals t k
  have y := U.originals t' u
  rw [x.2] at l w
  rw [y.2] at l
  simp only [cell,loop,map_cons,map_nil,cons.injEq,and_true] at l
  simp only [cell,loop,mem_cons,not_mem_nil,or_false] at w
  rcases w with rfl|rfl|rfl
  · rw [<-l.1,l.2.2]
  · rw [<-l.2.1,third y.1,third x.1,l.1]
  · rw [<-l.2.2,l.2.1]

theorem label (e : ∀ c, T.u (π c).1 = T.u c.1) (ha : T.ok a) :
    U.ink (π a) = T.ink a := by
  obtain ⟨i,_|_⟩ := a
  · obtain ⟨r,m,k⟩ := mem_flatten.mp (T.m.pair.subset ha)
    have h : r.map (relabel π false) ∈ U.Q := by rw [g.negative];exact mem_map_of_mem m
    have l := U.cb _ h _ (mem_map_of_mem k)
    rw [g.data,new_data T e,<-T.cb _ m i k] at l
    rw [<-recode g.direction]
    exact l
  · obtain ⟨r,m,k⟩ := mem_flatten.mp (show i ∈ T.E from ha)
    have h : r.map (relabel π true) ∈ U.P := by rw [g.positive];exact mem_map_of_mem m
    have l := U.ca _ h _ (mem_map_of_mem k)
    rw [g.data,new_data T e,<-T.ca _ m i k] at l
    rw [<-recode g.direction]
    exact l
end Changed

namespace Sector
variable (g : T.Sector a b L)
include g
theorem exchange_exists : ∃ U : Net F, T.Changed U (exchange a b) := by
  obtain ⟨U,x,y,z,_⟩ := net g.new_minimal T.hf
  exact ⟨U,x,y,z,g.dir⟩

theorem same_rays (t : T.Changed U (exchange a b)) : U.rays.Perm T.rays := by
  have k := faces_net U
  rw [t.positive,t.negative,new_faces T g.dir] at k
  exact k.symm.trans g.shifted_perm

theorem same_ok (t : T.Changed U (exchange a b)) : U.ok c ↔ T.ok c :=
  in_rays.symm.trans ((g.same_rays t).mem_iff.trans in_rays)

theorem new_turn (t : T.Changed U (exchange a b)) (h : T.ok c) :
    U.spin c = T.exchangedSpin a b c := by
  have k := t.transport (g.good _ h)
  rw [exchange_undo] at k
  rw [<-rev_side,k,exchangedSpin]

theorem clash (t : T.Changed U (exchange a b)) :
    T.ink a ≠ T.ink b.rev ∧ T.ink b ≠ T.ink a.rev := by
  have u := diff_rev ((g.same_ok t).mpr g.left)
  have v := diff_rev ((g.same_ok t).mpr g.right)
  have m := t.label g.same_data g.left
  have n := t.label g.same_data g.right
  have k := t.label g.same_data g.left.rev
  have l := t.label g.same_data g.right.rev
  rw [g.fixed mem_cons_self] at m
  have f : b ≠ a.rev := by
    intro p; have e := congrArg Prod.snd p;rw [Ray.rev_snd,g.faces] at e;simp at e
  rw [exchange_off f (Ne.symm (rev_ne b))] at n
  rw [exchange,transpose_left] at k
  rw [exchange,transpose_right] at l
  rw [m,l] at u
  rw [n,k] at v
  exact ⟨u,v⟩

end Sector

end Net
end Crown.Frame
