import Crown.Surface

/-! A finite cyclic permutation representation and its right regular action. -/
namespace Crown
open Col
variable {d : Job} {m : Nat} [NeZero m]

def res (m : Nat) [NeZero m] (a : Int) : Fin m :=
  ⟨(a % m).toNat, by
    have p := NeZero.ne m
    have h := Int.emod_lt_of_pos a (show (0:Int) < m by omega)
    omega⟩

theorem val_res (a : Int) : ((res m a).val : Int) = a % m :=
  Int.toNat_of_nonneg (Int.emod_nonneg a (Int.natCast_ne_zero.mpr (NeZero.ne m)))

@[simp] theorem res_zero : res m 0 = 0 := by
  apply Fin.ext
  simp [res]

theorem res_eq_zero {r : Int} (h : res m r = 0) : r % (m:Int) = 0 := by
  rw [<-val_res,h]; rfl

theorem res_add (r s : Int) : res m (r+s) = res m r + res m s := by
  apply Fin.ext
  apply Int.ofNat_inj.mp
  rw [val_res,Fin.val_add,Int.natCast_emod,Int.natCast_add,val_res,val_res,<-Int.add_emod]

structure Cycle (d : Job) (m : Nat) [NeZero m] where
  V : Type
  run : Col -> Fin m -> V -> V
  zero : forall i p, run i 0 p = p
  add : forall i a b p, run i b (run i a p) = run i (a+b) p
  rows : forall s p, run z (res m (entry d s z))
    (run y (res m (entry d s y)) (run x (res m (entry d s x)) p)) = p
  sep : forall i j a b, i ≠ j -> (forall p, run i a p = run j b p) -> a = 0

namespace Cycle
variable (A : Cycle d m)

def frame : Frame d where
  G := {g : A.V -> A.V // Function.Surjective g}
  unit := ⟨id,fun u => ⟨u,rfl⟩⟩
  go g i n := ⟨fun p => A.run i (res m n) (g.val p),by
    intro t
    obtain ⟨u,hu⟩ := g.property (A.run i (res m (-n)) t)
    refine ⟨u,?_⟩
    change A.run i (res m n) (g.val u) = t
    rw [hu,A.add,<-res_add,Int.add_left_neg,res_zero,A.zero]⟩
  zero g i := Subtype.ext (funext (fun p => by
    change A.run i (res m 0) (g.val p) = g.val p
    rw [res_zero,A.zero]))
  add g i a b := Subtype.ext (funext (fun p => by
    change A.run i (res m b) (A.run i (res m a) (g.val p)) = A.run i (res m (a+b)) (g.val p)
    rw [A.add,res_add]))
  row g s := Subtype.ext (funext (fun p => A.rows s (g.val p)))

theorem parts (g : A.frame.G) (i j : Col) (a b : Int) (h : i ≠ j)
    (e : A.frame.go g i a = A.frame.go g j b) : res m a = 0 := by
  apply A.sep i j _ (res m b) h
  intro t
  obtain ⟨p,rfl⟩ := g.property t
  exact congrFun (congrArg Subtype.val e) p

theorem fixed (g : A.frame.G) (i : Col) (a : Int) (h : A.frame.go g i a = g) :
    a % (m:Int) = 0 := by
  apply res_eq_zero
  have ne : i ≠ succ i := by cases i <;> decide
  exact A.parts g i (succ i) a 0 ne (by rw [h,A.frame.zero])

theorem apart (g : A.frame.G) (i j : Col) (a b : Int) (h : i ≠ j)
    (e : A.frame.go g i a = A.frame.go g j b) : A.frame.go g i a = g := by
  have zero := A.parts g i j a b h e
  apply Subtype.ext
  funext p
  change A.run i (res m a) (g.val p) = _
  rw [zero,A.zero]

end Cycle

def combine (A B : Frame d) : Frame d where
  G := Prod A.G B.G
  unit := (A.unit,B.unit)
  go p i n := (A.go p.1 i n,B.go p.2 i n)
  zero _ _ := Prod.ext (A.zero _ _) (B.zero _ _)
  add _ _ _ _ := Prod.ext (A.add _ _ _ _) (B.add _ _ _ _)
  row _ _ := Prod.ext (A.row _ _) (B.row _ _)

theorem separated1 (A : Cycle .C1 12) (B : Cycle .C1 38) :
    (combine A.frame B.frame).Separated := by
  constructor
  · intro g i a h
    have h1 := A.fixed g.1 i a (congrArg Prod.fst h)
    have h2 := B.fixed g.2 i a (congrArg Prod.snd h)
    change a = 0 \/ 228 <= a.natAbs
    omega
  · intro g i j a b ne h
    exact Prod.ext (A.apart _ _ _ _ _ ne (congrArg Prod.fst h))
      (B.apart _ _ _ _ _ ne (congrArg Prod.snd h))

theorem separated5 (A : Cycle .C5 52) : A.frame.Separated := by
  refine ⟨?_,A.apart⟩
  intro g i a h
  have t := A.fixed g i a h
  change a = 0 \/ 52 <= a.natAbs
  omega

end Crown
