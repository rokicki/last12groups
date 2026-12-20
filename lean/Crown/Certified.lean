import Crown.ReadOne
import Crown.ReadFive

/-! All exclusions used in the star checks are justified by
a replayed disk program. -/
namespace Crown.Frame
open List Col
open Class12 (D Row Rows Paint par par_perm Integral Exact roll roll_perm
  Motion Rotates Rotations on_set injective_on map_extends nodup_cons_parts
  row_sub allperm par_point par_map par_xor par_agree)
variable {d : Job} {F : Frame d} {u : F.Names} {P Q : Rows} {r s : Row} {n : Int}


def exclusions (d : Job) : Bans :=
  match d with
  | .C1 => Packet.firstDisks.table
  | .C5 => Packet.fifthDisks.table

theorem checked_disks {T : Net F} (h : T.Best) : T.Avoids (exclusions d) := by
  cases d
  · exact Packet.firstDisks.sound h
  · exact Packet.fifthDisks.sound h

end Crown.Frame
