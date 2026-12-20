import Crown.Layers
/-! The actual oriented list visits the matrix layers in order. -/
namespace Crown.Frame
open List Col
open Class12 (D Row Rows Paint par par_perm Integral Exact roll roll_perm
  Motion Rotates Rotations on_set injective_on map_extends nodup_cons_parts
  row_sub allperm par_point par_map par_xor par_agree)
variable {F : Frame .C1} {u : F.Names} {P Q : Rows} {r s : Row} {n : Int}

namespace Net
variable {T : Net F} {i j : D}
variable {a b c : Ray}

noncomputable section
open Classical

open Crown.Frame.One


variable {L : Bans} {B : Book} {n : Nat} {l : List Arc} {q : Queue} {x : Int}

def tables (T : Net F) (L : Bans) (a : Ray) (n : Nat) :=
  (walk T.spin a n).map (T.listAt L)

theorem tables_equal (ha : T.ok a) (L : Bans) (n : Nat) :
    T.tables L a n=layers (catalog .C1) L (T.place a) n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [layers,walk,map_cons,<-layers,tables,walk,map_cons,<-tables,ih ha.spin,place_spin ha,list_at ha]

theorem tables_split (T : Net F) (L : Bans) (a : Ray) (i j : Nat) :
    T.tables L a (i+j)=T.tables L a i ++ T.tables L (T.ray a i) j := by
  rw [tables,walk_add,map_append];rfl

theorem tile_step {e : Arc} (h : T.TileAt L B a e) (u : Covers q (n,T.point a) x) :
    Covers (scan B (T.tables L a e.len) n q) (n+e.len,T.point (T.ray a e.len))
      (x-e.cash.pay B) := by
  have z : Covers (layer B n q (T.listAt L a)) (n+e.len,T.point (T.ray a e.len))
      (x-e.cash.pay B) := by
    rw [<-h.right]
    rw [<-h.left] at u
    exact layer_new u B h.mem
  have w := h.positive
  generalize e.len=k at *
  cases k with
  | zero => omega
  | succ k =>
    rw [tables,walk,map_cons,scan]
    exact scan_old z _ _ _

theorem Journey.sweep (h : T.Journey L B a l) (u : Covers q (n,T.point a) x) :
    Covers (scan B (T.tables L a (duration l)) n q)
      (n+duration l,T.point (T.ray a (duration l))) (x-outlay B l) := by
  induction l generalizing n q x a with
  | nil => simpa [duration,tables,walk,scan,ray,advance,outlay] using u
  | cons e l ih =>
    rw [Journey] at h
    have w := ih h.2 (tile_step h.1 u)
    have k : duration (e::l)=e.len+duration l := by simp [duration]
    have v : outlay B (e::l)=e.cash.pay B+outlay B l := by simp [outlay]
    rw [k,tables_split,scan_append,v,ray,advance_add,<-Nat.add_assoc,<-Int.sub_sub]
    rw [show (T.tables L a e.len).length=e.len by simp [tables]]
    exact w

theorem circuit_limit (ha : T.ok a) (p : T.startAt B a) (t : T.Best) (f : T.Avoids L)
    (h : circuits B (catalog .C1) L (T.place a)) :
    ((T.fan (T.home a)).map (T.spend B)).sum ≤ ((T.val a:Int)-6)*scale := by
  obtain ⟨l,k,e⟩ := circumference ha t f p
  have y := (k.complete ha e).2.2
  have w := k.sweep (improve_self ∅ (0,T.point a) 0)
  rw [e,ha.read.2,tables_equal ha,Nat.zero_add] at w
  rw [circuits] at h
  have j := pass_case h (gate_mem ha f)
  change circuitTest B _ _ ((T.gate L a).state (T.guest a.rev)) at j
  rw [state_gate ha,circuitTest,show (T.place a).w.length=T.val a from star_len _ _] at j
  have z := w.bound j
  rw [scale] at z ⊢
  omega
end


end Net
end Crown.Frame
