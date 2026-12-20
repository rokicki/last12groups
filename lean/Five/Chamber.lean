import Five.Reject
import Crown.Finite

/-! A state of the actual dual graph is a signed row. A side is
indexed by the initial color of its positive edge. -/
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

open Sight
variable {i0 : Col}

structure Chamber (T : Net F) where
  pos : Bool
  row : Row
  has : row ∈ signedRows T.P T.Q pos

theorem signed_nd (T : Net F) (h : Bool) : (signedRows T.P T.Q h).flatten.Nodup := by
  cases h
  · exact T.m.pair.nodup_iff.mp T.m.distinct
  · exact T.m.distinct

theorem signed_mem (ha : T.ok a) : a.1 ∈ (signedRows T.P T.Q a.2).flatten := by
  cases a.2
  · exact T.m.pair.subset ha
  · exact ha

def ok.room (ha : T.ok a) : Chamber T :=
  ⟨a.2,(mem_flatten.mp (signed_mem ha)).choose,(mem_flatten.mp (signed_mem ha)).choose_spec.1⟩

theorem ok.member_room (ha : T.ok a) : a.1 ∈ ha.room.row :=
  (mem_flatten.mp (signed_mem ha)).choose_spec.2

@[simp] theorem room_pos (ha : T.ok a) : ha.room.pos = a.2 := rfl

theorem room_eq (ha : T.ok a) {m : Chamber T} (h : a.2 = m.pos)
    (e : a.1 ∈ m.row) : ha.room = m := by
  obtain ⟨b,r,g⟩ := m
  change a.2 = b at h
  subst b
  have z := only_one (signed_nd T a.2) ha.room.has g ha.member_room e
  cases z
  rfl

theorem room_side (ha : T.ok a) : ha.side.room = ha.room := by
  apply room_eq _ (side_snd _ _)
  have h : ha.room.row ∈ signedRows T.P T.Q a.2 := ha.room.has
  have v := ha.member_room
  change (if a.2 then T.p (T.p a.1) else T.q a.1) ∈ ha.room.row
  unfold signedRows at h
  split at h
  next e =>
    rw [ite_eq_left e]
    have b : (ha.room.row.map T.p).Perm ha.room.row :=
      (T.rot.pos _ h) ▸ roll_perm _
    exact on_set b (on_set b v)
  next e =>
    rw [ite_eq_right e]
    have b : (ha.room.row.map T.q).Perm ha.room.row :=
      (T.rot.neg _ h) ▸ roll_perm _
    exact on_set b v

namespace Chamber
variable (m : Chamber T)

theorem face : F.Face T.u m.row := T.m.toMapPair.signed_face _ _ m.has

theorem choice (i : Col) : ∃ e ∈ m.row, T.start e = i := by
  obtain ⟨l,p,q,g,t,k,u,v,w,_⟩ := m.face.raw
  rw [k]
  cases i
  · exact ⟨l,by simp,congrArg Prod.fst u⟩
  · exact ⟨p,by simp,congrArg Prod.fst v⟩
  · exact ⟨q,by simp,congrArg Prod.fst w⟩

def edge (i : Col) := (m.choice i).choose
theorem edge_mem (i : Col) : m.edge i ∈ m.row := (m.choice i).choose_spec.1
theorem edge_color (i : Col) : T.start (m.edge i) = i := (m.choice i).choose_spec.2

theorem sole {e} (h : e ∈ m.row) (k : T.start e = i0) : m.edge i0 = e := by
  have nd : (m.row.map T.start).Nodup := by
    obtain ⟨l,p,q,g,t,r,u,v,w,_⟩ := m.face.raw
    simp [start,r,u,v,w]
  exact injective_on nd (m.edge_mem _) h ((m.edge_color _).trans k.symm)

def aim (i : Col) : Ray := (m.edge i,m.pos)
theorem aimed (i : Col) : T.ok (m.aim i) :=
  T.m.toMapPair.signed_subset m.has (m.edge_mem i)

theorem at_home (i : Col) : (m.aimed i).room = m := room_eq _ rfl (m.edge_mem _)

def cross (i : Col) := (m.aimed i).rev.room

end Chamber

theorem room_aim (ha : T.ok a) (e : T.start a.1 = i0) : ha.room.aim i0 = a :=
  Prod.ext (ha.room.sole ha.member_room e) rfl

theorem room_cross (ha : T.ok a) (e : T.start a.1 = i0) : ha.room.cross i0 = ha.rev.room := by
  exact room_eq _ (congrArg (fun r : Ray => r.rev.2) (room_aim ha e))
    (by change (ha.room.aim i0).rev.1 ∈ ha.rev.room.row;rw [room_aim ha e];exact ha.rev.member_room)

theorem Chamber.back (m : Chamber T) (i : Col) : (m.cross i).cross i = m := by
  have v := room_cross (m.aimed i).rev (m.edge_color i)
  refine v.trans ?_
  apply room_eq _ (by simp [Chamber.aim])
  exact m.edge_mem _

end


end Net
end Crown.Frame
