import Crown.FourList

/-! Exhaustive generation of short non-four stars. -/
namespace Crown.Frame
open List Col
open Class12 (D Row Rows Paint par par_perm Integral Exact roll roll_perm
  Motion Rotates Rotations on_set injective_on map_extends nodup_cons_parts
  row_sub allperm par_point par_map par_xor par_agree)
variable {d : Job} {F : Frame d} {u : F.Names} {P Q : Rows} {r s : Row} {n : Int}


theorem load_limit (d : Job) (i : Col) (h : Bool) (s : Ink) :
    -3 ≤ load d h i s ∧ load d h i s ≤ 3 := by
  cases d <;> cases i <;> cases h <;> cases s <;> decide

theorem atoms_limit (d : Job) (i : Col) (L : List Atom) :
    -(6*(L.length:Int)) ≤ (L.map (Atom.weight d i)).sum ∧
    (L.map (Atom.weight d i)).sum ≤ 6*(L.length:Int) := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have := load_limit d i a.pos a.val.first
    have := load_limit d i a.pos a.val.last
    rw [map_cons,sum_cons,Atom.weight,length_cons]
    omega

def extensions (i : Col) (p : Atom) :=
  (atoms i (!p.pos)).filter (adj i p)

def grow (d : Job) (i : Col) (a p : Atom) (t : Int) : Nat -> List Star
  | 0 => if t=0 ∧ adj i p a then [[]] else []
  | n+1 =>
    if t.natAbs > 6*(n+1) then []
    else (extensions i p).flatMap (fun q =>
      (grow d i a q (t+q.weight d i) n).map (q.dot :: ·))

def shortStars (d : Job) (i : Col) (h : Bool) (n : Nat) :=
  (atoms i h).flatMap fun a =>
    (grow d i a a (a.weight d i) (n-1)).map (a.dot :: ·)

def stars (d : Job) (i : Col) (h : Bool) (n : Nat) :=
  if n=4 then fourStars i h else shortStars d i h n

variable {i : Col} {t : Int} {a p : Atom} {L : List Atom} {h : Bool}

theorem grow_mem (all : ∀ x ∈ L, x ∈ atoms i x.pos)
    (r : through (fun x y => adj i x y) p L a)
    (z : t + (L.map (Atom.weight d i)).sum=0) :
    L.map Atom.dot ∈ grow d i a p t L.length := by
  induction L generalizing t p with
  | nil =>
    rw [through_nil] at r
    simp only [map_nil,sum_nil,Int.add_zero] at z
    simp [grow,z,r]
  | cons b L ih =>
    have l := atoms_limit d i (b::L)
    rw [forall_mem_cons] at all
    rw [through_cons] at r
    rw [length_cons] at l
    have k : ¬ t.natAbs > 6*(L.length+1) := by omega
    rw [map_cons,sum_cons,<-Int.add_assoc] at z
    rw [map_cons,length_cons,grow,ite_eq_right k]
    refine mem_flatMap.mpr ⟨b,?_,mem_map_of_mem (ih all.2 r.2 z)⟩
    have u := r.1
    simp only [adj,Bool.and_eq_true,beq_iff_eq] at u
    exact mem_filter.mpr ⟨u.1.1 ▸ all.1,r.1⟩

theorem short_mem (all : ∀ x ∈ a::L, x ∈ atoms i x.pos)
    (r : Round (fun x y => adj i x y) (a::L))
    (z : ((a::L).map (Atom.weight d i)).sum=0) :
    (a::L).map Atom.dot ∈ shortStars d i a.pos (a::L).length := by
  rw [map_cons,sum_cons] at z
  rw [forall_mem_cons] at all
  exact mem_flatMap.mpr ⟨a,all.1,mem_map_of_mem (grow_mem all.2 r z)⟩
end Crown.Frame

namespace Crown.Frame
open List Col
open Class12 (D Row Rows Paint par par_perm Integral Exact roll roll_perm
  Motion Rotates Rotations on_set injective_on map_extends nodup_cons_parts
  row_sub allperm par_point par_map par_xor par_agree)
variable {d : Job} {F : Frame d} {u : F.Names} {P Q : Rows} {r s : Row} {n : Int}

namespace Net
variable {T : Net F} {i j : D}
variable {a b c : Ray}

noncomputable section
open Classical

theorem all_atoms (ha : T.ok a) (v : T.val a≠4) :
    ∀ x ∈ T.chain a, x ∈ atoms (T.base a) x.pos := by
  intro x m
  obtain ⟨b,h,rfl⟩ := mem_map.mp m
  obtain ⟨hb,k⟩ := on_ring ha h
  rw [<-same_origin hb ha k]
  exact atom_mem hb (by rw [val,k];exact v)

theorem chain_adj (ha : T.ok a) (v : T.val a≠4) :
    Round (fun x y => adj (T.base a) x y) (T.chain a) := by
  rw [chain,round_map,round_near (closes ha)]
  intro b m
  obtain ⟨hb,k⟩ := on_ring ha m
  rw [<-same_origin hb ha k]
  exact adj_mem hb (by rw [val,k];exact v)

theorem star_mem (ha : T.ok a) (l : T.val a < if d=.C1 then 92 else 26) :
    T.star a ∈ stars d (T.base a) a.2 (T.val a) := by
  unfold stars
  split
  next v => exact star_four ha v
  next v =>
    have e := all_atoms ha v
    have t := chain_adj ha v
    have u := avg_balance ha v l
    have k : T.chain a = T.atom a :: (T.chain a).tail := by
      have y := ha.size
      rw [chain,ring]
      cases x : T.val a with
      | zero => omega
      | succ => rfl
    rw [k] at e t u
    have w := short_mem e t u
    rw [<-k,chain,map_map,length_map,ring_len] at w
    exact w
end


end Net
end Crown.Frame
