import Five.Long

/-! Number the medium center graphs starting at one. Index zero
is reserved for the graph for every degree from twelve on. -/
namespace Crown.Frame.Sight
open List Col
variable {α : Type} {u v : Nat} {c : Col} {s t : Tone}

open Class12 (roll)


structure Graph where
  j : Nat
  lines : List Line
  deriving Inhabited

def Graph.layer (G : Graph) (k : Nat) := G.lines.filter (fun x => x.pos == k)

def graphs (C : Registry) :=
  Graph.mk 0 (distant C) :: C.M.indices.map (fun j => ⟨j+1,medium C j⟩)

structure Loop where
  n : Nat
  j : Nat
  edge : Nat → Line

def Loop.Follows (s : Loop) (G : Graph) :=
  s.j=G.j ∧ ∀ k<s.n, s.edge k ∈ G.lines

def Loop.Closed (s : Loop) := ∀ k<s.n, (s.edge k).dst=(s.edge (nextN s.n k)).src

end Crown.Frame.Sight

namespace Crown.Frame
open List Col
open Class12 (D Row Rows Paint par par_perm Integral Exact roll roll_perm
  Motion Rotates Rotations on_set injective_on map_extends nodup_cons_parts
  row_sub allperm par_point par_map par_xor par_agree)

namespace Net
variable {T : Net five} {i j : D}
variable {a b c : Ray}

noncomputable section
open Classical

open Sight
variable {i0 : Col}
variable {sense : Bool} {axis : Col}

variable {k : Nat} {w : List Nat}

variable {i : Col} {h : Bool} {B : Bans}

variable {C : Registry} {H : Hub} {v u0 : Reader} {l : List Reader} {j : Nat}


structure Ride (T : Net five) (C : Registry) (v : Reader) (j : Nat) : Prop where
  ok : T.ok v.1
  pos : v.1.2=true
  high : 8 ≤ T.val v.1
  long : j=0 → 12 ≤ T.val v.1 ∧ v.2=true
  mid : j≠0 → j-1 < C.M.cells.size ∧
    C.M.get (j-1)=T.viewStar (T.base v.1) v.2 v.1 ∧ T.val v.1 ≤ 10

def trip (T : Net five) (C : Registry) (v : Reader) (j : Nat) : Sight.Loop :=
  ⟨T.val v.1,j,fun k => if j=0 then T.distantAt C (T.positioned v k)
    else T.mediumAt C v.2 (T.positioned v k) k⟩

namespace Ride
variable (r : T.Ride C v j)
include r

theorem graph (t : T.Ready C) :
    ∃ G ∈ graphs C, (T.trip C v j).Follows G := by
  by_cases e : j=0
  · refine ⟨_,mem_cons_self,e,?_⟩
    intro k _
    rw [trip];simp only [ite_eq_left e]
    exact distant_in t (r.ok.pace _ _) (by rw [positioned,pace_val r.ok];exact (r.long e).1)
  obtain ⟨b,f,_⟩ := r.mid e
  refine ⟨_,mem_cons_of_mem _ (mem_map_of_mem (mem_range.mpr b)),?_,?_⟩
  · exact (Nat.sub_add_cancel (by omega : 1 ≤ j)).symm
  intro k h
  simp only [trip,ite_eq_right e]
  exact medium_in t r.ok r.pos r.high f h

theorem closed : (T.trip C v j).Closed := by
  intro k h
  simp only [trip,positioned]
  split
  next e =>
    have q := r.long e
    rw [pace_next r.ok _ h,q.2]
    exact distant_fit (r.ok.pace _ _) C (by rw [pace_val r.ok];exact q.1)
  · exact medium_fit r.ok _ _ h

omit r in
theorem pos_at (k : Nat) : ((T.trip C v j).edge k).pos = if j=0 then 0 else k := by
  rw [trip];split <;> rfl

omit r in
theorem code (k : Nat) :
    ((T.trip C v j).edge k).code = T.ticket C.D (T.positioned v k) := by
  rw [trip];split <;> rfl

theorem count (e : j ≠ 0) : (C.M.get (j-1)).length = T.val v.1 := by
  rw [(r.mid e).2.1,view_len]

end Ride
end


end Net
end Crown.Frame
