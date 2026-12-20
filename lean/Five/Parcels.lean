import Five.PruneGraph
import Crown.FinishOne

/-! A partition into low groups and individual high readings.
All indices refer to concrete incidences on the sphere. -/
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

variable {r : Row}

inductive Parcel where
  | low (l : List Reader)
  | high (v : Reader) (j : Nat)
  deriving Inhabited

def Parcel.members : Parcel → List Reader
  | .low l => l
  | .high v _ => [v]

def owned (T : Net five) (o : Parcel) : Rows :=
  o.members.map (fun v => T.home v.1)

def ValidPart (T : Net five) (C : Registry) : Parcel → Prop
  | .low l => T.Batch C l
  | .high v j => T.Ride C v j

structure Layout (T : Net five) (C : Registry) where
  parts : List Parcel
  valid : ∀ o ∈ parts, T.ValidPart C o
  covers : (parts.flatMap T.owned).Perm T.Z

theorem medium_record (t : T.Ready C) (ha : T.AtBasis C.basis sense a)
    (u : 8 ≤ T.val a) (v : T.val a ≤ 10) :
    ∃ j, T.Ride C (a,sense) j := by
  have h := contains_iff_mem.mp (Std.HashSet.mem_ofList.mp ha.2.2)
  have g := t.extra.2.2.2.1 _ h
  have l := T.view_len (T.base a) sense a
  obtain ⟨i,f⟩ := Book.found (g.resolve_left (by omega))
  exact ⟨_+1,ha.1,ha.2.1,u,by simp,fun _ => ⟨i,f,v⟩⟩

theorem alone (t : T.Ready C) (h : T.ungrouped r) :
    ∃ o, T.ValidPart C o ∧ T.owned o = [r] := by
  have y0 := Net.four h.1
  have w0 : T.fan r ≠ [] := by rw [ne_eq,← length_eq_zero_iff,fanlen];omega
  obtain ⟨a,m0⟩ := exists_mem_of_ne_nil _ w0
  have ha := fan_ok h.1 m0
  have e := origin h.1 m0
  have f : T.val a = deg r := congrArg deg e
  have g := even_val ha
  unfold even4 at g
  by_cases v : T.val a ≤ 10
  · obtain ⟨b,d,u,k⟩ := anchor t.all t.best ha v
    have q : T.val b = T.val a := congrArg deg u
    by_cases w : T.val b ≤ 6
    · refine ⟨.low [(b,d)],Or.inl ⟨_,rfl,t.listed k w,
        h.2 b k.1 (u.trans e) k.2.1 _⟩,?_⟩
      simp [owned,Parcel.members,u,e]
    obtain ⟨j,l⟩ := medium_record t k (by omega) (by omega)
    exact ⟨.high (b,d) j,l,by simp [owned,Parcel.members,u,e]⟩
  have make (b : Ray) (hb : T.ok b) (d : b.2=true) (u : T.home b=r) :
      ∃ o, T.ValidPart C o ∧ T.owned o = [r] := by
    have z : 12 ≤ T.val b := by rw [val,u];omega
    have q : T.Ride C (b,true) 0 :=
      ⟨hb,d,Nat.le_trans (by decide) z,fun _ => ⟨z,rfl⟩,fun n => (n rfl).elim⟩
    exact ⟨.high (b,true) 0,q,by simp [owned,Parcel.members,u]⟩
  by_cases d : a.2=true
  · exact make a ha d e
  · exact make _ ha.spin (by simp [d]) ((spin_home ha).trans e)

theorem singles_list (t : T.Ready C) {s : Rows} (u : ∀ r ∈ s, T.ungrouped r) :
    ∃ l : List Parcel, (∀ o ∈ l, T.ValidPart C o) ∧ l.flatMap T.owned=s := by
  induction s with
  | nil => exact ⟨[],by simp,rfl⟩
  | cons r s ih =>
    rw [forall_mem_cons] at u
    obtain ⟨o,h,e⟩ := alone t u.1
    obtain ⟨l,v,g⟩ := ih u.2
    exact ⟨o::l,forall_mem_cons.mpr ⟨h,v⟩,by rw [flatMap_cons,g,e];rfl⟩

theorem has_layout (t : T.Ready C) : Nonempty (Layout T C) := by
  obtain ⟨p,s,h,u,e⟩ := family T t.list t.brace
  obtain ⟨l,r,g⟩ := singles_list t u
  refine ⟨⟨p.map (fun H => Parcel.low (T.team H)) ++ l,forall_mem_append.mpr ⟨?_,r⟩,?_⟩⟩
  · intro o m
    obtain ⟨H,y,rfl⟩ := mem_map.mp m
    exact Or.inr ⟨H,h _ y,rfl⟩
  · rw [flatMap_append,flatMap_map,g]
    exact e.symm

end


end Net
end Crown.Frame
