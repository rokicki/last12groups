import Five.Raw

/-! Pools for the pair and triple cases, indexed by the two
internal spokes of the attached four. -/
namespace Crown.Frame.Sight
open List Col
variable {α : Type} {u v : Nat} {c : Col} {s t : Tone}

open Class12 (roll)


abbrev FourIndex := Std.HashMap (Int × Int) (List Nat)

namespace Registry
def pool (C : Registry) (a : Nat) := C.live.filter (fun i => (C.L.get i).kind == a)
def fours (C : Registry) := C.live.filter (fun i => (C.L.get i).core == little)
def fork (C : Registry) (u : Nat) := (-C.raw u 2,-C.raw u 3)
def fourIndex (C : Registry) := indexBy C.fork C.fours

def attachAt (C : Registry) (I : FourIndex) (a b : Nat) :=
  if C.raw a 0 = -C.raw b 1 then choices I (C.raw a 5,C.raw b 2) else []

def short (C : Registry) (I : FourIndex) :=
  let right := C.pool 2
  (C.pool 1).flatMap fun a => right.flatMap fun b =>
    (C.attachAt I a b).map fun e => [a,b,e]

def large (C : Registry) (I : FourIndex) :=
  let s := C.pool 3
  s.flatMap fun a => s.flatMap fun b => s.flatMap fun c =>
    (C.attachAt I a b).flatMap fun e =>
    (C.attachAt I b c).flatMap fun f =>
    (C.attachAt I c a).map fun g => [a,b,c,e,f,g]

def groups (C : Registry) :=
  let t := C.fourIndex
  (C.short t ++ C.large t).filter fun q => !(badGroup (C.rings q))

def allLow (C : Registry) := (C.pool 0).map (fun i => [i]) ++ C.groups

theorem short_mem {C : Registry} {a b e : Nat} (p : a ∈ C.pool 1) (q : b ∈ C.pool 2)
    (r : e ∈ C.attachAt C.fourIndex a b) :
    [a,b,e] ∈ C.short C.fourIndex := over_cases p (over_cases q (mem_map_of_mem r))

theorem large_mem {C : Registry} {a b c e f g : Nat}
    (p : a ∈ C.pool 3) (q : b ∈ C.pool 3) (r : c ∈ C.pool 3)
    (u : e ∈ C.attachAt C.fourIndex a b) (v : f ∈ C.attachAt C.fourIndex b c)
    (w : g ∈ C.attachAt C.fourIndex c a) :
    [a,b,c,e,f,g] ∈ C.large C.fourIndex :=
  over_cases p (over_cases q (over_cases r (over_cases u (over_cases v (mem_map_of_mem w)))))

end Registry
end Crown.Frame.Sight

namespace Crown.Frame
open List Col
open Class12 (D Row Rows Paint par par_perm Integral Exact roll roll_perm
  Motion Rotates Rotations on_set injective_on map_extends nodup_cons_parts
  row_sub allperm par_point par_map par_xor par_agree)
variable {r s : Row}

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


theorem Listed.in_pool (p : T.Listed C v) (h : T.role v.2 v.1 = k) :
    T.labelAt C v ∈ C.pool k := mem_filter.mpr ⟨p.live,beq_iff_eq.mpr (p.role.trans h)⟩

theorem Ready.in_pool (t : T.Ready C) (p : T.Rect5 sense a) (h : T.role sense a = k) :
    T.labelAt C (a,sense) ∈ C.pool k := (t.rectangle p).in_pool h

theorem Ready.attach (t : T.Ready C) (p : T.Rect5 sense a) (r : T.Rect5 sense b)
    (e : T.lead sense a = b) :
    T.labelAt C (T.brace sense a,!sense) ∈ C.attachAt C.fourIndex
      (T.labelAt C (a,sense)) (T.labelAt C (b,sense)) := by
  subst b
  have f := p.braced t.list t.brace
  have x0 := t.rectangle p
  have y0 := t.rectangle r
  have z0 := t.four f
  have m : T.labelAt C (T.brace sense a,!sense) ∈ C.fours :=
    mem_filter.mpr ⟨z0.live,beq_iff_eq.mpr (z0.center.trans f.2.2)⟩
  have u : T.positioned (T.lead sense a,sense) 1 = a.rev := lead_back p.1 sense
  have n := index_mem C.fork m
  have h : C.fork (T.labelAt C (T.brace sense a,!sense)) =
      (C.raw (T.labelAt C (a,sense)) 5,C.raw (T.labelAt C (T.lead sense a,sense)) 2) := by
    rw [Registry.fork,z0.raw,z0.raw,x0.raw,y0.raw]
    simp only [positioned,brace_two p f,brace_three p f,naked_rev,Int.neg_neg]
  rw [Registry.attachAt,← h,ite_eq_left]
  · exact n
  · rw [x0.raw,y0.raw,u,naked_rev,Int.neg_neg];rfl

end


end Net
end Crown.Frame
