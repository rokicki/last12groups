import Crown.Shift
/-! Summing a function of the signed triangle label by rays. -/
namespace Crown.Frame
open List Col
open Class12 (D Row Rows Paint par par_perm Integral Exact roll roll_perm
  Motion Rotates Rotations on_set injective_on map_extends nodup_cons_parts
  row_sub allperm par_point par_map par_xor par_agree)
variable {d : Job} {F : Frame d} {u : F.Names} {P Q : Rows} {r s : Row} {n : Int}

noncomputable section

def charge (u : F.Names) (f : Ink -> Int) (P : Rows) :=
  (P.map (fun r => f (F.label (r.map u)))).sum

def account (u : F.Names) (P Q : Rows) (f : Bool -> Ink -> Int) :=
  charge u (f false) Q + charge u (f true) P

theorem triple {a : D -> Ink} (h : ∀ r ∈ P, F.Face u r) (c : Colored u P a)
    (f : Ink -> Int) :
    (P.flatten.map (fun i => f (a i))).sum = 3 * charge u f P := by
  induction P with
  | nil => rfl
  | cons r P ih =>
    unfold Colored at c
    rw [forall_mem_cons] at h c
    have k := ih h.2 c.2
    have z : (r.map (fun i => f (a i))).sum = 3 * f (F.label (r.map u)) := by
      rw [map_inj_left.mpr (show ∀ i ∈ r, f (a i) = f (F.label (r.map u)) from
        fun i m => congrArg f (c.1 i m))]
      obtain ⟨l,r,m,_,_,rfl,_⟩ := h.1.raw
      simp
      omega
    rw [flatten_cons,map_append,sum_append,k,z]
    simp only [charge,map_cons,sum_cons]
    omega

theorem signed_worth : account u P Q
    (fun b s => if b then entry d s x else -entry d s x) = F.bill u P - F.bill u Q := by
  have aux : charge u (fun s => -entry d s x) Q = -F.bill u Q := by
    induction Q with
    | nil => rfl
    | cons t Q ih => simp only [charge,bill,map_cons,sum_cons] at *; omega
  change charge u (fun s => -entry d s x) Q + F.bill u P = _
  rw [aux]
  omega

theorem count_weight (c : Ink -> Nat) :
    account u P Q (fun _ s => (c s : Int)) = weight2 u c P Q := by
  have aux (P : Rows) : charge u (fun s => (c s : Int)) P = weight u c P := by
    induction P with
    | nil => rfl
    | cons r P ih => simp only [charge,weight,map_cons,sum_cons] at *; omega
  unfold account weight2
  rw [aux,aux]
  omega

theorem account_eq {v : F.Names} {A B : Rows}
    (e : ∀ f, account u P Q f = account v A B f) :
    F.bill u P - F.bill u Q = F.bill v A - F.bill v B ∧
    price u P Q = price v A B := by
  have a (c : Ink -> Nat) : weight2 u c P Q = weight2 v c A B := by
    have t := e (fun _ s => (c s : Int))
    rw [count_weight,count_weight] at t
    omega
  rw [<-signed_worth,<-signed_worth,e,price,price,a,a]
  exact ⟨rfl,rfl⟩

namespace Net
variable {T : Net F}

theorem ray_account {c : Ray -> Ink} (T : Net F)
    (p : ∀ r ∈ T.P, F.Face u r) (q : ∀ r ∈ T.Q, F.Face u r)
    (a : Colored u T.P (fun i => c (outs i))) (b : Colored u T.Q (fun i => c (ins i)))
    (f : Bool -> Ink -> Int) :
    T.total (fun a => f a.2 (c a)) = 3 * account u T.P T.Q f := by
  have m := sum_eq (T.m.pair.map (fun i => f false (c (ins i))))
  rw [triple q b] at m
  rw [total,rays,map_append,map_map,map_map,sum_append]
  change (T.E.map (fun i => f false (c (ins i)))).sum +
    (T.E.map (fun i => f true (c (outs i)))).sum = _
  rw [m,triple p a,account]
  omega

theorem ray_total (T : Net F) (f : Bool -> Ink -> Int) :
    T.total (fun a => f a.2 (T.ink a)) = 3 * account T.u T.P T.Q f :=
  ray_account T T.m.pos T.m.neg T.ca T.cb f

end Net
end
end Crown.Frame
