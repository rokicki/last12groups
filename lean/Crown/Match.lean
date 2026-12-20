import Crown.Account
/-! Equality at every visit, using the given order of the two rims. -/
namespace Crown.Frame
open List Col
open Class12 (D Row Rows Paint par par_perm Integral Exact roll roll_perm
  Motion Rotates Rotations on_set injective_on map_extends nodup_cons_parts
  row_sub allperm par_point par_map par_xor par_agree)
variable {d : Job} {F : Frame d} {u : F.Names} {P Q : Rows} {r s : Row} {n : Int}

def loadList (d : Job) (i : Col) (h : Bool) : List Ink -> Int
  | [] => 0
  | s::l => load d h i s + loadList d i (!h) l

def Slice.profile (d : Job) (p : Slice) := (p.col,loadList d p.col p.pos p.labels)
def Pip.profile (p : Pip) := (p.col,p.power)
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

variable {U V : Sketch} {I : List Ray}

variable {R : List Pip} {G : Panel}

theorem load_eq (ha : T.ok a) (k : Nat) :
    loadList d (T.base a) a.2 ((walk T.spin a k).map T.ink) =
      ((walk T.spin a k).map T.debit).sum := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    rw [walk,map_cons,loadList,map_cons,sum_cons,<-ih ha.spin,spin_base ha,spin_snd]
    rfl

theorem wire_eq (h : T.Sound L) (e : R.map Pip.profile =
    (L.map T.look).map (Slice.profile d)) : wire R (T.names L) = L.map T.seat := by
  induction L generalizing R with
  | nil => simp [wire,names]
  | cons w L ih =>
    cases R with
    | nil => contradiction
    | cons p R =>
      obtain ⟨a,k⟩ := w
      rw [sound_cons] at h
      rw [map_cons,map_cons,map_cons,cons.injEq] at e
      have y := e.1
      simp only [Pip.profile,Slice.profile,look,Prod.mk.injEq,load_eq (a:=a) h.1.1] at y
      change p.fix (T.home a)::wire R (T.names L)=_
      rw [Pip.fix,map_cons,ih h.2 e.2,y.1,y.2];rfl

theorem Shows.length (s : T.Shows U L I)
    (t : G.rim.map Pip.profile=U.rim.map (Slice.profile d)) : G.rim.length=L.length := by
  have h := congrArg List.length t
  rwa [<-s.rim,length_map,length_map,length_map] at h

theorem Shows.payment (s : T.Shows U L I) (g : G.Built d)
    (t : G.rim.map Pip.profile=U.rim.map (Slice.profile d))
    (m : G.core.length=Q.length) :
    Build d (L.map T.seat) (score G.bills)
      (pile (widths G.rim) (T.names L) ++ pile G.core Q) := by
  have k := g (T.names L) Q (by rw [names,length_map,s.length t]) m
  rw [<-s.rim] at t
  rwa [wire_eq s.sound t] at k
end


end Net
end Crown.Frame
