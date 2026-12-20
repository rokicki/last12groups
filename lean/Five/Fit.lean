import Five.Wedge

/-! The incidence statements hold for both sizes of groups. -/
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


def Geometry (T : Net five) (l : List Reader) : Prop :=
  (∀ s ∈ joins l.length, T.Tied l s) ∧
  (∀ s ∈ rims l.length, T.EndsAt l s)

theorem Batch.geometry (p : T.Batch C l) (t : T.Ready C) : T.Geometry l := by
  rcases p with ⟨v,rfl,_,_⟩|⟨H,q,rfl⟩
  · simp [Geometry,joins,rims,wedges]
  have f (z0 : Nat) := in_wedge (z0:=z0) q.fst q.snd (q.fst.braced t.list t.brace) rfl rfl
    (l:=T.team H) (x0:=0) (y0:=1)
  cases g : H.full
  · have e : T.team H = [(H.a,H.dir),(T.second H,H.dir),(T.brace H.dir H.a,!H.dir)] := by
      simp [team,rects,spans,g]
    have a := f (z0:=2) (by rw [e];simp) (by rw [e];simp)
      (by rw [e];simp) (by rw [e];rfl) (by rw [e];rfl) (by rw [e];rfl)
    rw [Geometry,team_size,g]
    exact a
  · have e : T.team H = [(H.a,H.dir),(T.second H,H.dir),(T.thirdAt H,H.dir),
        (T.brace H.dir H.a,!H.dir),(T.brace H.dir (T.second H),!H.dir),
        (T.brace H.dir (T.thirdAt H),!H.dir)] := by simp [team,rects,spans,g]
    have a := f (z0:=3) (by rw [e];simp) (by rw [e];simp) (by rw [e];simp)
      (by rw [e];rfl) (by rw [e];rfl) (by rw [e];rfl)
    have b := in_wedge q.snd (q.more g) (q.snd.braced t.list t.brace)
      (lead_lead q.fst.1 _) rfl (l:=T.team H) (x0:=1) (y0:=2) (z0:=4)
      (by rw [e];simp) (by rw [e];simp) (by rw [e];simp)
      (by rw [e];rfl) (by rw [e];rfl) (by rw [e];rfl)
    have c := in_wedge (q.more g) q.fst ((q.more g).braced t.list t.brace)
      (lead_trail q.fst.1 _) rfl (l:=T.team H) (x0:=2) (y0:=0) (z0:=5)
      (by rw [e];simp) (by rw [e];simp) (by rw [e];simp)
      (by rw [e];rfl) (by rw [e];rfl) (by rw [e];rfl)
    rw [Geometry,team_size,g]
    exact ⟨forall_mem_append.mpr ⟨forall_mem_append.mpr ⟨a.1,b.1⟩,c.1⟩,
      forall_mem_append.mpr ⟨forall_mem_append.mpr ⟨a.2,b.2⟩,c.2⟩⟩

theorem Batch.rim_nd (p : T.Batch C l) :
    ((rims l.length).map Prod.fst).Nodup := by
  rcases p.lens with e|e|e <;> rw [e] <;> decide

theorem Batch.rim_clear (p : T.Batch C l) :
    ∀ s ∈ rims l.length, inside l.length s.1=false ∧ inside l.length s.2=false := by
  rcases p.lens with e|e|e <;> rw [e] <;> decide

end


end Net
end Crown.Frame
