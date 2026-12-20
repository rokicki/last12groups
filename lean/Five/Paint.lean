import Five.Chips
/-! Certifying planarity of the models. At the initial vertex of each
edge use a path from a common origin. Each discrepancy around a face
is the sum modulo two of the boundaries in its supplied filling. -/
namespace Crown.Frame
open List Col
open Class12 (D Row Rows Paint par par_perm Integral Exact roll roll_perm
  Motion Rotates Rotations on_set injective_on map_extends nodup_cons_parts
  row_sub allperm par_point par_map par_xor par_agree)
variable {d : Job} {F : Frame d} {u : F.Names} {P Q : Rows} {r s : Row} {n : Int}

namespace Orb

def reduce : Row → Row
  | [] => []
  | i::r =>
    let t := reduce r
    if i ∈ t then t.erase i else i::t

theorem reduced (X : Paint) (r : Row) : par X (reduce r) = par X r := by
  induction r with
  | nil => rfl
  | cons i r h =>
    rw [reduce,par,← h]
    split
    next hi =>
      have e := par_perm (perm_cons_erase hi) X
      rw [e,par]
      simp
    · rfl

structure Routes where
  paths : Array Row
  cuts : Array (List Nat)

namespace Routes
variable (g : Routes)

def path (i : D) : Row := g.paths[i.2]?.getD []
def cut (L : Rows) (i : D) : Rows :=
  (g.cuts[i.2]?.getD []).filterMap (fun j => L[j]?)

def check (L : Rows) (i j : D) : Bool :=
  reduce (i :: (g.path i ++ g.path j ++ (g.cut L i).flatten)) == []

def face (L : Rows) (r : Row) : Bool :=
  match r with
  | [i,j,k] => g.check L i j && g.check L j k && g.check L k i
  | _ => false

def valid (L : Rows) := L.all (g.face L)

def potential (X : Paint) : Paint := fun i => par X (g.path i)

theorem step {L : Rows} {i j : D} (h : g.check L i j)
    (X : Paint) (k : ∀ r ∈ L, par X r = false) :
    g.potential X j = (g.potential X i ^^ X i) := by
  have b : par X (g.cut L i).flatten = false := by
    apply Class12.par_flat
    intro r hr
    obtain ⟨t,_,eq⟩ := mem_filterMap.mp hr
    exact k _ (mem_of_getElem? eq)
  have m := reduced X (i :: (g.path i ++ g.path j ++ (g.cut L i).flatten))
  rw [beq_iff_eq.mp h,par,par,Class12.par_append,b,Bool.xor_false,Class12.par_append] at m
  unfold potential
  revert m
  cases X i <;> cases par X (g.path i) <;> cases par X (g.path j) <;> decide

theorem exact (h : g.valid (P++Q)) : Exact P Q := by
  intro X xp xq
  have k := forall_mem_append.mpr ⟨xp,xq⟩
  have e (r) (hr : r ∈ P++Q) : Integral X (g.potential X) r := by
    have f := all_eq_true.mp h r hr
    unfold face at f
    split at f
    next i j t =>
      simp only [Bool.and_eq_true] at f
      simp only [Integral,roll,cons_append,nil_append,map_cons,map_nil,cons.injEq,and_true]
      exact ⟨g.step f.1.1 X k,g.step f.1.2 X k,g.step f.2 X k⟩
    · contradiction
  exact ⟨_,forall_mem_append.mp e⟩
end Routes
end Orb
end Crown.Frame
