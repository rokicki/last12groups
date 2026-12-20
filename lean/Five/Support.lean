import Five.Occupy

/-! Induction on the pruning passes. All groups and all closed
walks actually used remain present after every pass. -/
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
variable {A : Layout T C} {p u : Pin} {o : Parcel}

variable {S : Stock}

structure Covers (A : Layout T C) (S : Stock) : Prop where
  low : ∀ l, Parcel.low l ∈ A.parts → T.bundle C l ∈ S.low
  high : ∀ v j, Parcel.high v j ∈ A.parts →
    ∃ G ∈ S.high, (T.trip C v j).Follows G

theorem Layout.initial (A : Layout T C) (t : T.Ready C) : Covers A (initial C) :=
  ⟨fun _ h => Batch.cases (A.valid _ h) t,fun _ _ h => Ride.graph (A.valid _ h) t⟩

theorem Layout.Has.is_out (h : A.Has (.low l) p) (g : encloses (.low l) p = false) :
    p ∈ Sight.outside (T.stripsOf C l) := by
  rw [Sight.outside,mem_filter,strips_len,fits_iff]
  exact ⟨h.2,congrArg Bool.not g⟩

theorem Covers.seen (s : Covers A S) (h : A.Has o p) (t : T.Ready C)
    (g : encloses o p = false) :
    S.seen.contains (T.ticket C.D (T.pointed o.members p)) := by
  cases o with
  | low l =>
    refine seen_low (s.low l h.1) (mem_map.mpr ⟨p,h.is_out g,?_⟩)
    exact Fits.read h.2 h.low t
  | high v j =>
    obtain ⟨G,x0,_,u⟩ := s.high v j h.1
    have y0 := seen_high x0 (u _ h.high_zero.2)
    rw [Ride.code] at y0
    rw [h.high_point];exact y0

theorem Covers.both (s : Covers A S) (h : A.Has o p) (t : T.Ready C)
    (g : encloses o p = false) :
    S.seen.contains (-T.ticket C.D (T.pointed o.members p)) := by
  obtain ⟨b,u,m,z⟩ := A.find t (h.ok t).rev
  have y := s.seen m t (h.external m t z g)
  rw [z,ticket_rev] at y;exact y

theorem Covers.more (s : Covers A S) (t : T.Ready C) : Covers A S.next := by
  constructor
  · intro l e
    refine mem_filter.mpr ⟨s.low l e,all_eq_true.mpr ?_⟩
    intro w h
    obtain ⟨p,k,rfl⟩ := mem_map.mp h
    change p ∈ Sight.outside (T.stripsOf C l) at k
    rw [Sight.outside,mem_filter,fits_iff,strips_len] at k
    have f : A.Has (.low l) p := ⟨e,k.1⟩
    change S.seen.contains (-valAt (T.stripsOf C l) p) = true
    rw [k.1.read f.low t]
    exact s.both f t (by simpa only [Bool.not_eq_eq_eq_not,Bool.not_true,encloses,Parcel.members] using k.2)
  · intro v j e
    obtain ⟨G,m,h,b⟩ := s.high v j e
    have r : T.Ride C v j := A.valid _ e
    have u (k : Nat) (w : k < (T.trip C v j).n) :
        (T.trip C v j).edge k ∈ G.lines.filter (fun a => S.seen.contains (-a.code)) := by
      refine mem_filter.mpr ⟨b _ w,?_⟩
      rw [Ride.code]
      have d : A.Has (.high v j) (0,k) := ⟨e,⟨Nat.zero_lt_succ _,w⟩⟩
      exact s.both d t (by simp [encloses,Parcel.members,inside,joins,wedges])
    refine ⟨_,mem_map_of_mem m,h,fun k w => ?_⟩
    simp only [Graph.select]
    split
    · exact u k w
    · exact trim_keeps r.closed (fun i v => trim_keeps r.closed u v) w

theorem Layout.support (A : Layout T C) (t : T.Ready C) : Covers A (Sight.retained C) :=
  (((A.initial t).more t).more t).more t

end


end Net
end Crown.Frame
