import Crown.Read
/-! A boundary occurrence can be described by its outgoing ray
and how many triangles have already been removed there. -/
namespace Crown.Frame
abbrev Stamp := Bool × Ink
abbrev Bay := Ray × Nat
def score (K : List Stamp) : Account := fun f => (K.map (fun k => f k.1 k.2)).sum
theorem score_append (K L : List Stamp) (f : Rate) : score (K++L) f = score K f + score L f := by
  simp [score]
end Crown.Frame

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

def debit (T : Net F) (a : Ray) := load d a.2 (T.base a) (T.ink a)
def seat (T : Net F) (e : Bay) : Port :=
  ⟨T.base e.1,T.home e.1,((walk T.spin e.1 e.2).map T.debit).sum⟩
def visits (T : Net F) (e : Bay) : Rows := replicate e.2 (T.home e.1)
def stamp (T : Net F) (a : Ray) : Stamp := (a.2,T.ink a)
def Opened (T : Net F) (L : List Bay) (K : List Stamp) (P : Rows) :=
  T.Hole (L.map T.seat) (L.map Prod.fst) (score K) (L.flatMap T.visits ++ P)

theorem seat_single (T : Net F) (a : Ray) : T.seat (a,1) = T.port a := by
  simp [seat,walk,port,debit]

theorem seat_back (ha : T.ok a) (k : Nat) :
    T.seat (a,k+1) = plus d (T.ray a k).2 (T.ink (T.ray a k)) (T.seat (a,k)) := by
  have y := same_origin (ha.adv k) ha (ha.loc k)
  simp only [seat,walk_add _ _ k 1,walk.eq_2 _ _ 0,walk.eq_1,map_append,sum_append,
    map_cons,map_nil,sum_cons,sum_nil,Int.add_zero,plus,toll,Port.add,debit,ray] at *
  rw [y]

theorem seat_front (ha : T.ok a) (k : Nat) :
    T.seat (a,k+1) = plus d a.2 (T.ink a) (T.seat (T.spin a,k)) := by
  simp only [seat,walk,map_cons,sum_cons,plus,toll,Port.add,debit,spin_home ha,spin_base ha,Int.add_comm]

theorem Opened.turn (h : T.Opened (L++M) K P) : T.Opened (M++L) K P := by
  unfold Opened at *
  simp only [map_append,flatMap_append] at *
  exact (h.turn (by simp)).replace (fun _ => rfl) (perm_append_comm.append_right _)

theorem Opened.turn1 {x : Bay} (h : T.Opened (x::L) K P) : T.Opened (L++[x]) K P :=
  Opened.turn (L:=[x]) h

theorem Triple.begin (g : T.Triple a b c) :
    T.Opened [(a,1),(b,1),(c,1)] [T.stamp a] [] := by
  have h := Hole.seed g.first
  rw [cell,loop,g.2.1,g.2.2.1] at h
  unfold Opened
  simp only [map_cons,map_nil,seat_single]
  refine h.replace (fun f => ?_) ?_
  · simp [score,stamp]
  · exact Perm.refl _
end


end Net
end Crown.Frame
