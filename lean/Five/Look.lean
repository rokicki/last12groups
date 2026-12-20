import Five.Chamber
/-! Interpret partial dual graphs using actual faces and actual
two-valued lists. -/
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

def Chamber.tile (m : Chamber T) : Chip := ⟨m.pos,F.label (m.row.map T.u),m.row⟩

theorem room_ink (ha : T.ok a) : ha.room.tile.ink = T.ink a := by
  have g : ha.room.row ∈ signedRows T.P T.Q a.2 := ha.room.has
  change F.label (ha.room.row.map T.u) = if a.2 then T.a a.1 else T.b a.1
  unfold signedRows at g
  split at g
  next e => rw [ite_eq_left e]; exact (T.ca _ g _ ha.member_room).symm
  next e => rw [ite_eq_right e]; exact (T.cb _ g _ ha.member_room).symm

def Chamber.read (m : Chamber T) := T.offer (m.aim Col.x)

theorem start_ray (T : Net F) (a : Ray) :
    T.start a.1 = if a.2 then T.base a else pred (T.base a) := by
  obtain ⟨i,_|_⟩ := a <;> simp [base,stop]

theorem room_read (ha : T.ok a) : ha.room.read = T.offer a := by
  have pos : T.start a.1 = Col.x ∨ T.start (T.side a).1 = Col.x ∨
      T.start (T.side (T.side a)).1 = Col.x := by
    rw [start_ray,start_ray T (T.side a),start_ray T (T.side (T.side a)),
      side_snd,side_snd,side_snd,side_base ha,corner ha,across]
    cases T.base a <;> cases a.2 <;> decide
  rcases pos with h|h|h
  · rw [Chamber.read,room_aim ha h]
  · rw [← room_side ha,Chamber.read,room_aim ha.side h,offer_side ha]
  · rw [← room_side ha,← room_side ha.side,Chamber.read,room_aim ha.side.side h,
        offer_side ha.side,offer_side ha]

theorem Chamber.contains (m : Chamber T) : m.read.has m.tile.ink := by
  conv => rw [← m.at_home Col.x,room_read,room_ink]
  unfold offer withFour
  split <;> first | simp | skip
  all_goals split <;> first | simp | skip
  all_goals split <;> simp

def world (T : Net F) (axis : Col) : World (Chamber T) where
  tone a := dye (inv axis) a.read
  step a c := a.cross (Sight.rot axis c)
  back a c := a.back (Sight.rot axis c)

theorem world_step (ha : T.ok a) {axis : Col} (h : T.start a.1 = Sight.rot axis i0) :
    (T.world axis).step ha.room i0 = ha.rev.room := room_cross ha h

theorem world_tone (ha : T.ok a) (axis : Col) :
    (T.world axis).tone ha.room = dye (inv axis) (T.offer a) := by
  change dye _ ha.room.read = _
  rw [room_read]

def mounted (T : Net five) (axis : Col) : Mounted (T.world axis) T.u T.P T.Q axis where
  tile m := m.tile
  present m := ⟨m.has,rfl⟩
  fixed m t l r := by
    have v : ((T.world axis).tone m).has (hue (inv axis) m.tile.ink) :=
      (dye_fixed (inv axis) m.read m.tile.ink).trans m.contains
    rw [Tone.has,l,r,Bool.or_self,beq_iff_eq] at v
    rw [v,hue_back]
  near m c := by
    let i := Sight.rot axis c
    exact ⟨rfl,m.edge i,(m.aimed i).rev.member_room,m.edge_mem i,m.edge_color i⟩

theorem safe_view {T : Net five} {axis : Col} {L : List Fact} {m : Chamber T}
    (z : Truth (T.world axis) m L) (roots : Option (List Nat)) : clash L roots = false :=
  Sight.safe (T.mounted axis) T.m z roots

end


end Net
end Crown.Frame
