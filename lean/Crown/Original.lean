import Crown.Compare

/-! Start a replacement from a complete tiling by the original cells. -/
namespace Crown.Frame
open List Col
open Class12 (D Row Rows Paint par par_perm Integral Exact roll roll_perm
  Motion Rotates Rotations on_set injective_on map_extends nodup_cons_parts
  row_sub allperm par_point par_map par_xor par_agree)
variable {d : Job} {F : Frame d} {u : F.Names} {P Q : Rows} {r s : Row} {n : Int}

namespace Net
variable {T : Net F} {i j : D}
variable {a b c : Ray}

open Tile Loop
variable {A B : List Tile} {t : Tile}

def original (T : Net F) (t : Tile) := T.ok t.a ∧ t = T.cell t.a
def extract (T : Net F) (b : Bool) (r : Row) :=
  T.cell ((order b r).headD default)
def collection (T : Net F) := T.P.map (T.extract true) ++ T.Q.map (T.extract false)

theorem original.good (h : T.original t) : Good T.site t := by rw [h.2];exact cell_good h.1

theorem original.ray (h : T.original t) (e : a ∈ t.loop) : T.ok a ∧ Turns (T.cell a) t := by
  obtain ⟨p,u⟩ := h
  rw [u] at e ⊢
  simp only [cell,loop,mem_cons,not_mem_nil,or_false] at e
  rcases e with rfl|rfl|rfl
  · exact ⟨p,Or.inl rfl⟩
  · exact ⟨p.side.side,Or.inr (Or.inl (by rw [cell_turn p.side,cell_turn p,cycle3]))⟩
  · exact ⟨p.side,Or.inr (Or.inr (cell_turn p))⟩

theorem extract_ok (p : Bool) (m : r ∈ (if p then T.P else T.Q)) :
    T.original (T.extract p r) ∧ (T.extract p r).loop = order p r ∧
    (T.extract p r).ink = F.label (r.map T.u) ∧ (T.extract p r).pos = p := by
  cases p with
  | true =>
    change r ∈ T.P at m
    obtain ⟨i,j,k,_,_,rfl,_⟩ := (T.m.pos _ m).raw
    have t := T.rot.pos _ m
    simp only [roll,map_cons,map_nil,cons_append,nil_append,cons.injEq,and_true] at t
    have ei : i ∈ T.E := row_sub m (by simp)
    have a : T.side (outs i) = outs k := congrArg outs ((congrArg T.p t.1).trans t.2.1)
    have b : T.side (outs k) = outs j := congrArg outs ((congrArg T.p t.2.2).trans t.1)
    change T.original (T.cell (outs i)) ∧ _ ∧ _ ∧ _
    refine ⟨⟨ei,rfl⟩,?_,T.ca _ m i (by simp),rfl⟩
    change [outs i,T.side (T.side (outs i)),T.side (outs i)] = _
    rw [a,b]
    rfl
  | false =>
    change r ∈ T.Q at m
    obtain ⟨i,j,k,_,_,rfl,_⟩ := (T.m.neg _ m).raw
    have t := T.rot.neg _ m
    simp only [roll,map_cons,map_nil,cons_append,nil_append,cons.injEq,and_true] at t
    have ek : k ∈ T.E := T.m.pair.symm.subset (row_sub m (by simp))
    have a : T.side (ins k) = ins i := congrArg ins t.2.2
    have b : T.side (ins i) = ins j := congrArg ins t.1
    refine ⟨⟨ek,rfl⟩,?_,T.cb _ m k (by simp),rfl⟩
    change [ins k,T.side (T.side (ins k)),T.side (ins k)] = _
    rw [a,b]
    rfl

theorem originals (T : Net F) : ∀ t ∈ T.collection, T.original t := by
  intro t m
  rcases mem_append.mp m with h|h
  · obtain ⟨r,e,rfl⟩ := mem_map.mp h
    exact (extract_ok (T:=T) true e).1
  · obtain ⟨r,e,rfl⟩ := mem_map.mp h
    exact (extract_ok (T:=T) false e).1

theorem arranged_loops (T : Net F) : loops T.collection = faces T.P T.Q := by
  rw [collection,loops_append,loops,loops,map_map,map_map,faces]
  apply congr (congrArg List.append (map_inj_left.mpr fun r m => (extract_ok (T:=T) true m).2.1))
  exact map_inj_left.mpr fun r m => (extract_ok (T:=T) false m).2.1

theorem collection_price (T : Net F) (f : Rate) :
    ledger T.collection f = account T.u T.P T.Q f := by
  have k (b : Bool) : ledger ((if b then T.P else T.Q).map (T.extract b)) f =
      charge T.u (f b) (if b then T.P else T.Q) := by
    rw [ledger,map_map,charge]
    apply congrArg sum
    apply map_inj_left.mpr
    intro r m
    obtain ⟨_,_,h,t⟩ := extract_ok b m
    rw [Function.comp_apply,costOf,h,t]
  rw [collection,ledger_append,account,Int.add_comm]
  exact congr (congrArg Int.add (k false)) (k true)

end Net
end Crown.Frame
