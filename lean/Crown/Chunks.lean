import Crown.Packets
/-! Combine bounded-size kernel checks without reducing all packets
in a single proof. -/
namespace Crown.Frame.Packet
open List

theorem together {d : Job} {p q : List Nat} (h : test d p) (t : test d q) :
    test d (p++q) := by
  rw [test,all_append,Bool.and_eq_true]
  exact ⟨h,t⟩

structure Certified (d : Job) where
  codes : List Nat
  pass : test d codes

def join {d : Job} (p q : Certified d) : Certified d :=
  ⟨p.codes++q.codes,together p.pass q.pass⟩

def Certified.table {d : Job} (v : Certified d) := bans (decode v.codes)

theorem Certified.sound {d : Job} {F : Frame d} {T : Net F} (v : Certified d)
    (t : T.Best) : T.Avoids v.table := verified t v.pass

end Crown.Frame.Packet
