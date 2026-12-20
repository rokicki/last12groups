import Crown.VertexSum

/-! Euler's inequality contradicts balanced accounts. -/
namespace Crown.Frame
open List Col
open Class12 (D Row Rows Paint par par_perm Integral Exact roll roll_perm
  Motion Rotates Rotations on_set injective_on map_extends nodup_cons_parts
  row_sub allperm par_point par_map par_xor par_agree)
variable {d : Job} {F : Frame d} {u : F.Names} {P Q : Rows} {r s : Row} {n : Int}

namespace Net
variable {T : Net F} {i j : D}


theorem curvature_contradiction (T : Net F) (v : Ray -> Int) (Q : Int) (q : 0<Q)
    (u : 0≤T.total v)
    (h : ∀ r ∈ T.Z, ((T.fan r).map v).sum ≤ budget Q r) : False := by
  have e : (T.Z.map deg).sum+6 ≤ 6*T.Z.length :=
    T.m.toMapPair.curvature T.m.nonzero T.rot
  have k := sum_less (p:=T.Z) (f:=fun r => ((T.fan r).map v).sum) h
  rw [total_vertices] at u
  rw [budget_sum] at k
  have t : ((T.Z.map deg).sum:Int)-6*(T.Z.length:Int)<0 := by omega
  have w := Int.mul_neg_of_neg_of_pos t q
  omega

end Net
end Crown.Frame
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


variable {B : Book} {E : Ends} {L : Bans}

theorem Receipts.impossible (p : T.Receipts B E) (e : ExpenseTests B L)
    (f : T.Avoids L) : False := by
  apply T.curvature_contradiction (T.account B) scale (by decide) p.total
  intro r hr
  by_cases v : deg r=4
  · exact Int.le_of_eq (sum_fours hr v B)
  · exact sum_others hr v (fun _ => e.every p.best f)

end


end Net
end Crown.Frame

namespace Crown.Frame
open Crown.Frame.One

theorem class_one {B : Book} {E : Ends} {L : Bans} {F : Frame .C1} (sep : F.Separated)
    (f : ∀ T : Net F, T.Best -> T.Avoids L) (cost : Net.ExpenseTests B L)
    (s : allPlains B) (q : allFours B E) (u : allRims B E) (z : recognizers) :
    NoCharge F := by
  apply no_charge sep
  intro T t
  have r := f T t
  have w : T.Receipts B E := ⟨t,cost.funded t r,s,q,u,z⟩
  exact w.impossible cost r
end Crown.Frame
