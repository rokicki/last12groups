import Crown.Merit
import Crown.Bridge
/-! Choosing one minimum to which all tie break tests apply. -/
namespace Crown.Frame
open List Col
open Class12 (D Row Rows Paint par par_perm Integral Exact roll roll_perm
  Motion Rotates Rotations on_set injective_on map_extends nodup_cons_parts
  row_sub allperm par_point par_map par_xor par_agree)
variable {d : Job} {F : Frame d} {u : F.Names} {P Q : Rows} {r s : Row} {n : Int}

namespace Net
variable {T : Net F} {i j : D}

theorem same_price (T U : Net F) : price T.u T.P T.Q = price U.u U.P U.Q := by
  have h := T.m.small U.m.toMapPair U.m.nonzero
  have l := U.m.small T.m.toMapPair T.m.nonzero
  unfold leCost at h l
  exact Prod.ext (by omega) (by omega)

theorem area (T : Net F) :
    (if d=.C1 then (price T.u T.P T.Q).2 else (price T.u T.P T.Q).1) =
      T.P.length + T.Q.length := by
  have aux (P : Rows) : weight T.u (fun _ => 1) P = P.length := by
    induction P with
    | nil => rfl
    | cons p P ih => simp only [weight,map_cons,sum_cons,length_cons] at *;omega
  cases d with
  | C1 =>
    have k : (fun s => (cost .C1 s).2) = (fun _ => 1) := funext (by rintro (_|_|_|_) <;> rfl)
    simp only [price,weight2,k,↓reduceIte,aux]
  | C5 =>
    have k : (fun s => (cost .C5 s).1) = (fun _ => 1) := funext (by rintro (_|_|_|_) <;> rfl)
    simp only [price,weight2,k,reduceCtorEq,↓reduceIte,aux]

theorem bag_len (T : Net F) : 2*T.bag.length = 3*(T.P.length+T.Q.length) := by
  have a := size T.m.pos
  have b := size T.m.neg
  have c := T.m.pair.length_eq
  rw [bag,length_map,E]
  omega

theorem uniform (T U : Net F) : T.bag.length = U.bag.length := by
  have k := T.area
  rw [same_price T U,U.area] at k
  have := T.bag_len
  have := U.bag_len
  omega

theorem maximize (p : Net F -> Prop) (k : Nat) (ex : ∃ T, p T) :
    ∃ T, p T ∧ ∀ U, p U -> low U.bag k ≤ low T.bag k := by
  obtain ⟨T,h,g⟩ := choose_least (fun U => U.bag.length-low U.bag k) p ex
  refine ⟨T,h,fun U m => ?_⟩
  have l := g U m
  have := uniform T U
  have := low_bound U.bag k
  omega

theorem best (z : Net F) : ∃ T : Net F, T.Best := by
  obtain ⟨a,_,m⟩ := maximize (fun _ : Net F => True) 2 ⟨z,trivial⟩
  let p := fun U : Net F => low U.bag 2 = low a.bag 2
  obtain ⟨b,h,g⟩ := maximize p 3 ⟨a,rfl⟩
  obtain ⟨c,⟨e,f⟩,r⟩ := maximize (fun U => p U ∧ low U.bag 3 = low b.bag 3) 4 ⟨b,h,rfl⟩
  refine ⟨c,?_⟩
  intro U w
  have k := m U trivial
  unfold p at e
  rcases w with u|⟨u,t⟩
  · omega
  have l := g U (u.symm.trans e)
  have z := r U
  rcases t with j|⟨j,l⟩
  · omega
  exact Nat.not_lt_of_le (z ⟨u.symm.trans e,j.symm.trans f⟩) l

theorem Best.compare (t : T.Best) (h : F.MapPair u P Q n) (ne : n ≠ 0)
    (eq : price u P Q = price T.u T.P T.Q)
    {tail head : D -> Row} (g : Tagged P Q tail head) :
    ¬ Better T.bag (P.flatten.map head) := by
  have m : Minimal u P Q n := ⟨h,ne,by rw [eq];exact T.m.small⟩
  obtain ⟨U,_,rfl,rfl,_⟩ := net m T.hf
  intro v
  exact t U (better_end v (U.tagged g))

theorem Best.recolor (t : T.Best) (S : Pick T) : S.recolor.Best := t

end Net

def NoBest (F : Frame d) := ∀ T : Net F, T.Best -> False

theorem no_charge (h : F.Separated) (k : NoBest F) : NoCharge F := by
  intro u P Q n g
  by_cases e : n=0
  · exact e
  obtain ⟨w,m⟩ := minimize ⟨u,P,Q,n,g,e⟩
  obtain ⟨T,_⟩ := net m h
  obtain ⟨U,t⟩ := Net.best T
  exact False.elim (k U t)
end Crown.Frame
