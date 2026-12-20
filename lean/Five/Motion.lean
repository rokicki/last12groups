import Five.Chips
import Crown.Frames
/-! Numerical representatives of the midpoint actions in the 52 by 3
permutation representation. Any common change of input coordinates
preserves all row equations and all separations. -/
namespace Crown.Frame
open List Col
open Class12 (D Row Rows Paint par par_perm Integral Exact roll roll_perm
  Motion Rotates Rotations on_set injective_on map_extends nodup_cons_parts
  row_sub allperm par_point par_map par_xor par_agree)
variable {d : Job} {F : Frame d} {u : F.Names} {P Q : Rows} {r s : Row} {n : Int}

namespace Orb

abbrev State := Fin 52 × Fin 3
abbrev Relabel := {f : State → State // Function.Surjective f}

def shift (a : Nat) := Fin.ofNat 52 a
def table (a : Nat) (k : Fin 52) := Fin.ofNat 3 ((a / 52) / (3 ^ k.val))

def act (a : Nat) (r : State) : State := (r.1 + shift a,r.2 + table a r.1)
def inv (a : Nat) (r : State) : State := (r.1 - shift a,r.2 - table a (r.1 - shift a))

theorem plus_neg {m : Nat} [NeZero m] (x : Fin m) : x + -x = 0 := by
  rw [← Fin.sub_eq_add_neg,Fin.sub_self]

theorem sub_add {m : Nat} [NeZero m] (x y : Fin m) : x - y + y = x := by
  rw [Fin.sub_eq_add_neg,fassoc,show -y+y=y + -y by apply Fin.ext; simp only [Fin.val_add,Nat.add_comm],plus_neg,Fin.add_zero]

theorem add_sub {m : Nat} [NeZero m] (x y : Fin m) : x + y - y = x := by
  rw [Fin.sub_eq_add_neg,fassoc,plus_neg,Fin.add_zero]

theorem undo (a : Nat) (r : State) : act a (inv a r) = r := by
  simp only [act,inv,sub_add]

theorem redo (a : Nat) (r : State) : inv a (act a r) = r := by
  simp only [act,inv,add_sub]

def point (h : Relabel) (a : Nat) : five.G :=
  ⟨act a ∘ h.val, Function.Surjective.comp (fun x => ⟨_,undo a x⟩) h.property⟩

theorem align (a : Nat) (g : five.G) : ∃ h : Relabel, point h a = g := by
  refine ⟨⟨inv a ∘ g.val,Function.Surjective.comp (fun x => ⟨_,redo a x⟩) g.property⟩,
    Subtype.ext (funext (fun r => undo a (g.val r)))⟩

def walkTest (a b : Nat) (i : Col) (s : Ink) :=
  (finRange 52).all fun k =>
    act b (k,0) == a52.move i (res 52 (entry .C5 s i)) (act a (k,0))

theorem walks {a b : Nat} {i : Col} {s : Ink} (h : Relabel)
    (e : walkTest a b i s) :
    point h b = five.go (point h a) i (entry .C5 s i) := by
  apply Subtype.ext
  funext t
  change act b (h.val t) = a52.move i (res 52 (entry .C5 s i)) (act a (h.val t))
  obtain ⟨k,u⟩ := h.val t
  have m : act b (k,0) = a52.move i (res 52 (entry .C5 s i)) (act a (k,0)) :=
    beq_iff_eq.mp (all_eq_true.mp e k (mem_finRange k))
  simp only [act,Affine.move,Fin.zero_add,Prod.mk.injEq] at m
  simp only [act,Affine.move,fassoc,m.1,m.2]

def sample (a : Nat) := (finRange 6).map (fun k => act a (Fin.ofNat 52 k.val,0))

theorem sample_eq {h : Relabel} {a b : Nat} (e : point h a = point h b) :
    sample a = sample b := by
  apply map_inj_left.mpr
  intro k _
  obtain ⟨t,w⟩ := h.property (Fin.ofNat 52 k.val,0)
  have v := congrFun (congrArg Subtype.val e) t
  change act a (h.val t) = act b (h.val t) at v
  rwa [w] at v

end Orb
end Crown.Frame
