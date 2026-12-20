import Crown.Income
/-! Global summation of local budgets. -/
namespace Crown.Frame
open List Col
open Class12 (D Row Rows Paint par par_perm Integral Exact roll roll_perm
  Motion Rotates Rotations on_set injective_on map_extends nodup_cons_parts
  row_sub allperm par_point par_map par_xor par_agree)
variable {d : Job} {F : Frame d} {u : F.Names} {P Q : Rows} {r s : Row} {n : Int}


variable {α : Type} {l : List α} {w : α -> Int} {x : Int}

theorem constant_sum (e : ∀ a ∈ l, w a=x) :
    (l.map w).sum = (l.length:Int)*x := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [forall_mem_cons] at e
    rw [map_cons,sum_cons,e.1,ih e.2,length_cons,Int.natCast_add,Int.add_mul]
    simp [Int.add_comm]

theorem all_zero_sum (e : ∀ a ∈ l, w a=0) : (l.map w).sum=0 := by
  rw [constant_sum e,Int.mul_zero]

theorem only_term {a : α} (h : a ∈ l) (nd : l.Nodup)
    (e : ∀ b ∈ l, b≠a -> w b=0) : (l.map w).sum=w a := by
  obtain ⟨r,t⟩ := pluck h
  have y := (nodup_cons.mp (t.nodup_iff.mp nd)).1
  rw [sum_eq (t.map _),map_cons,sum_cons]
  have k : ∀ b ∈ r, w b=0 := fun b m =>
    e b (t.symm.subset (mem_cons_of_mem _ m)) (by intro q;subst b;exact y m)
  rw [all_zero_sum k,Int.add_zero]

def budget (Q : Int) (r : Row) := ((deg r:Int)-6)*Q

theorem budget_sum (L : Rows) (Q : Int) :
    (L.map (budget Q)).sum=(((L.map deg).sum:Int)-6*(L.length:Int))*Q := by
  induction L with
  | nil => simp
  | cons a l ih =>
    rw [map_cons,map_cons,sum_cons,sum_cons,ih,budget,length_cons,<-Int.add_mul]
    congr 1;omega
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


variable {B : Book} {L : Bans}

theorem sum_fours (hr : r ∈ T.Z) (v : deg r=4) (B : Book) :
    ((T.fan r).map (T.account B)).sum = budget scale r := by
  have h (a) (m : a ∈ T.fan r) : T.account B a= -halfUnit := by
    have j : T.val a=4 := (congrArg deg (origin hr m)).trans v
    have k : ¬T.free a := fun q => q.1 j
    have l : ¬T.inner a := fun q => q.1.1.1.1 j
    rw [account,spend_free k,relief,ite_eq_right l,due,ite_eq_left j]
    rfl
  rw [constant_sum h,fanlen,budget,v]
  rfl

theorem active (hr : r ∈ T.Z) : ∃ a, T.ok a ∧ T.home a=r := by
  have k := four hr
  have y : T.fan r≠[] := by rw [ne_eq,<-length_eq_zero_iff,fanlen];omega
  obtain ⟨a,h⟩ := exists_mem_of_ne_nil _ y
  exact ⟨a,fan_ok hr h,origin hr h⟩

theorem sum_others (hr : r ∈ T.Z) (v : deg r≠4)
    (s : ∀ a, T.ok a -> T.val a≠4 -> T.affordable B a) :
    ((T.fan r).map (T.account B)).sum ≤ budget scale r := by
  have h (a) (m : a ∈ T.fan r) : T.due a=0 := by rw [due,val,origin hr m,ite_eq_right v]
  unfold account
  rw [sum_minus,sum_plus,all_zero_sum h,Int.sub_zero]
  by_cases y : ∃ a ∈ T.fan r, T.inner a
  · obtain ⟨a,m,k⟩ := y
    have e : ∀ b ∈ T.fan r, b≠a -> T.relief B b=0 := by
      intro b n u
      rw [relief,ite_eq_right]
      exact fun p => u (k.2.only (fan_ok hr m) (fan_ok hr n)
        ((origin hr n).trans (origin hr m).symm) p.2)
    have j : deg r=6 := (congrArg deg (origin hr m).symm).trans k.2.val6
    rw [only_term m (fan_nd hr) e,relief,ite_eq_left k,spent,origin hr m,budget,j,scale]
    omega
  · have e : ∀ b ∈ T.fan r, T.relief B b=0 :=
      fun b m => ite_eq_right (fun p => y ⟨b,m,p⟩)
    rw [all_zero_sum e,Int.add_zero]
    obtain ⟨a,ha,j⟩ := active hr
    have u := s a ha (by rw [val,j];exact v)
    rw [affordable,val,j] at u
    exact u
end


end Net
end Crown.Frame
