import Crown.Seated

/-! Exchange just the two far ends of spokes a and b. -/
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
variable {X V : Paint} {π : Ray -> Ray}

def transpose (a b t : Ray) := if t=a then b else if t=b then a else t

def exchange (a b : Ray) := transpose a.rev b.rev

theorem transpose_left (a b : Ray) : transpose a b a = b := by simp [transpose]
theorem transpose_right (a b : Ray) : transpose a b b = a := by
  by_cases h : a=b
  · subst b; simp [transpose]
  · simp [transpose,Ne.symm h]

theorem exchange_off {r : Ray} (x : r ≠ a.rev) (y : r ≠ b.rev) : exchange a b r = r := by
  simp [exchange,transpose,x,y]

theorem exchange_preserves {α} {f : Ray -> α} (e : f a.rev = f b.rev) (r : Ray) :
    f (exchange a b r) = f r := by
  unfold exchange transpose
  split
  next k => rw [k,e]
  split
  next k => rw [k,e]
  rfl

theorem exchange_undo (a b r : Ray) : exchange a b (exchange a b r) = r := by
  by_cases p : r=a.rev
  · rw [p,exchange,transpose_left,transpose_right]
  by_cases q : r=b.rev
  · rw [q,exchange,transpose_right,transpose_left]
  · rw [exchange_off p q,exchange_off p q]

theorem exchange_rev (a b c : Ray) : (exchange a b c.rev).rev = transpose a b c := by
  have e (r : Ray) : c.rev = r.rev ↔ c=r := ⟨Ray.rev_bij,by rintro rfl;rfl⟩
  unfold exchange transpose
  simp only [e]
  split
  · exact Ray.rev_rev _
  split <;> exact Ray.rev_rev _

theorem clear_back (h : Clear (T.shifted π) X) (e : ∀ a, X (π a).1 = X a.1) :
    Clear (faces T.P T.Q) X := by
  have p (L : Loop) : par X (edges (L.map π)) = par X (edges L) := by
    induction L with
    | nil => rfl
    | cons a L ih => rw [map_cons,edges_cons,par,e,ih,edges_cons,par]
  exact fun L m => (p L).symm.trans (h _ (mem_map_of_mem m))

theorem exchange_even (ha : T.ok a) (hb : T.ok b) (q : T.home a = T.home b)
    (h : Clear (T.shifted (exchange a b)) X) (e : X a.1 = X b.1) :
    ∃ V, T.Seated (exchange a b) (atRay X V) := by
  have k := clear_back h (exchange_preserves (f:=fun i => X i.1) e)
  obtain ⟨V,w⟩ := (complete_net T).plan X k
  have f := same_bit hb ha q w
  have g : atRay X V a.rev = atRay X V b.rev := by rw [at_rev,at_rev,e,f]
  refine ⟨V,fun c hc => ?_⟩
  have u := exchange_preserves (f:=fun i => atRay X V i.rev)
    (a:=a) (b:=b) (by rw [Ray.rev_rev,Ray.rev_rev];exact f) (T.side c)
  exact (exchange_preserves g c).trans
    ((seats_original w c hc).trans ((congrArg (atRay X V) (rev_side T c).symm).trans u.symm))

def gradient (f : Ray -> Bool) : Paint := fun i => f (outs i) ^^ f (ins i)
def potential (f : Ray -> Bool) : Paint := fun i => f (outs i)

theorem from_gradient (f : Ray -> Bool) : atRay (gradient f) (potential f) = f := by
  funext a
  obtain ⟨i,_|_⟩ := a
  · change (f (outs i) ^^ (f (outs i) ^^ f (ins i))) = f (ins i)
    simp
  · rfl

theorem gradient_symm (f : Ray -> Bool) (a : Ray) :
    gradient f a.1 = (f a ^^ f a.rev) := by
  obtain ⟨i,_|_⟩ := a
  · exact Bool.xor_comm _ _
  · rfl

theorem lift_gradient {Y W : Paint} (h : T.Seated π (atRay (fun i => X i ^^ Y i) V))
    (k : T.Seated π (atRay Y W)) : T.Seated π (atRay X (fun i => V i ^^ W i)) := by
  have aux (r : Ray) : atRay X (fun i => V i ^^ W i) r =
      (atRay (fun i => X i ^^ Y i) V r ^^ atRay Y W r) := by
    simp only [atRay]
    split
    · rfl
    generalize V r.1 = t
    generalize W r.1 = u
    generalize X r.1 = m
    generalize Y r.1 = n
    cases t <;> cases u <;> cases m <;> cases n <;> decide
  intro c hc
  rw [aux,aux,h _ hc,k _ hc]

theorem exchange_plan {f : Ray -> Bool} (ha : T.ok a) (hb : T.ok b)
    (q : T.home a = T.home b) (g : T.Seated (exchange a b) f)
    (e : gradient f a.1 ≠ gradient f b.1) :
    Plan (T.shifted (exchange a b)) := by
  intro X h
  have k := (seated T (exchange a b) (α:=Bool))
  by_cases z : X a.1 = X b.1
  · obtain ⟨V,w⟩ := exchange_even ha hb q h z
    exact ⟨V,(k _).mp w⟩
  have y : T.Seated (exchange a b) (atRay (gradient f) (potential f)) := by
    rw [from_gradient];exact g
  have m := seats_flat y
  have t : Clear (T.shifted (exchange a b)) (fun i => X i ^^ gradient f i) := by
    intro l hl
    rw [par_xor,h l hl,m l hl]
    rfl
  have ne : (X a.1 ^^ gradient f a.1) = (X b.1 ^^ gradient f b.1) := by
    revert z e
    cases X a.1 <;> cases X b.1 <;> cases gradient f a.1 <;> cases gradient f b.1 <;> decide
  obtain ⟨V,w⟩ := exchange_even ha hb q t ne
  exact ⟨_,(k _).mp (lift_gradient w y)⟩

end Net
end Crown.Frame
