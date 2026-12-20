import Five.Accounts

/-! A pin in the directory, and the ray it denotes. The sense is
part of a reader, and can differ at the two ends of an edge. -/
namespace Crown.Frame.Sight
open List Col
variable {α : Type} {u v : Nat} {c : Col} {s t : Tone}

open Class12 (roll)

variable {P : Fees} {C : Registry} {S : Stock} {b : Bundle} {p : Pin} {G : Graph} {e : Line}


variable {q : Pin}

def Registry.atPin (C : Registry) (p : Pin) := (C.L.get p.1).fromPos p.2
def Registry.atLow (C : Registry) (p : Pin) := !(C.atPin p).site.near.isEmpty
def Registry.neighbor (C : Registry) (p : Pin) (f : Bool) : Pin :=
  let n := (C.L.get p.1).n
  (p.1, if f then nextN n p.2 else prevN n p.2)

def Registry.directClash (C : Registry) (p q : Pin) :=
  if forward p.2 then combined (C.rose p) ((C.rose q).turn .y)
  else combined (C.rose q) ((C.rose p).turn .y)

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

variable {C : Registry} {H : Hub} {u0 : Reader} {l : List Reader} {j : Nat}
variable {A : Layout T C} {p u : Pin} {o : Parcel}


variable {S : Stock} {P : Fees} {f : Bool} {x : Clip}

def OnPin (T : Net five) (C : Registry) (a : Ray) (p : Pin) (dir : Bool) :=
  ∃ v, T.Listed C v ∧ v.2=dir ∧ p.1=T.labelAt C v ∧ p.2<T.val v.1 ∧ T.positioned v p.2=a

theorem pin_exists (t : T.Ready C) (ha : T.ok a) (v : T.val a ≤ 6) :
    ∃ p d, T.OnPin C a p d := by
  obtain ⟨b,d,u,k⟩ := anchor t.all t.best ha (by omega)
  have q := t.listed k (by rw [val,u];exact v)
  obtain ⟨i,f,h⟩ := pace_all k.1 ha u.symm d
  exact ⟨(_,i),d,_,q,rfl,rfl,f,h⟩

theorem Fits.pin (h : T.Fits l p) (q : T.Batch C l) (t : T.Ready C) :
    T.OnPin C (T.pointed l p) ((T.bundle C l).idAt p) (peek l p.1).2 :=
  ⟨_,q.listed t (peek_mem h.1),rfl,peek_map _ h.1,h.2,rfl⟩

namespace OnPin
variable (v : T.OnPin C a p sense)
include v

theorem ok : T.ok a := by
  obtain ⟨u,h,_,_,_,rfl⟩ := v
  exact h.ok.pace _ _

theorem dir : forward p.2 = a.2 := by
  obtain ⟨u,h,_,_,_,rfl⟩ := v
  exact (pace_snd h.pos _ _ _).symm

theorem mem : p ∈ C.pins := by
  obtain ⟨u,h,_,e,f,_⟩ := v
  simpa only [← e] using h.pin f

theorem raw : C.signedAt p = T.naked C a := by
  obtain ⟨u,h,_,e,_,rfl⟩ := v
  rw [Registry.signedAt,e,h.raw]

theorem low : C.atPin p = T.actualLow sense a := by
  obtain ⟨u,h,rfl,e,_,rfl⟩ := v
  rw [Registry.atPin,e,h.entry,readAt,actual_pos h.ok];rfl

theorem neighbor_low (e : C.atLow p) : T.val a.rev ≤ 6 := by
  simp only [Registry.atLow,v.low,actual_site v.ok,sitAt,viewEnd] at e
  split at e
  · assumption
  · contradiction

theorem rose : T.Admits (T.base a) sense a (C.rose p) := by
  change T.Admits _ _ _ (C.atPin p).rose
  rw [v.low];exact actual_rose v.ok _

theorem more (f : Bool) :
    T.OnPin C (T.sweep (if f then sense else !sense) a) (C.neighbor p f) sense := by
  obtain ⟨u,h,rfl,e,k,rfl⟩ := v
  refine ⟨u,h,rfl,e,?_,?_⟩
  · simp only [Registry.neighbor,e,h.len]
    split;exact nextN_lt k;exact prevN_lt k
  · simp only [Registry.neighbor,e,h.len,positioned]
    split;exact pace_next h.ok _ k;exact pace_prev h.ok _ k

end OnPin

theorem together {d : Bool} {p q : Rose} (ha : T.ok a) (e : a.2=true)
    (x : T.Admits (T.base a) sense a p) (y : T.Admits (T.base a.rev) d a.rev q) :
    Sight.combined p (q.turn .y)=false := by
  have u : T.base a.rev = Sight.rot (T.base a) Col.y := by rw [across,ite_eq_left e];rfl
  rw [u] at y;exact x.pair y.turn ha e

theorem OnPin.clear {d : Bool} (x : T.OnPin C a p sense) (y : T.OnPin C a.rev u d) :
    C.directClash p u=false := by
  rw [Registry.directClash,x.dir]
  split
  next h => exact together x.ok h x.rose y.rose
  next h =>
    have z := x.rose
    have r := together x.ok.rev (by simp [h]) y.rose (sense:=d) (d:=sense) (q:=C.rose p)
    apply r
    rw [Ray.rev_rev]
    exact z

end


end Net
end Crown.Frame
