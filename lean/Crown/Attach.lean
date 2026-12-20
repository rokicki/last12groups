import Crown.Panel
/-! The three numeric operations for filling a hole. -/
namespace Crown.Frame
open List Col
open Class12 (D Row Rows Paint par par_perm Integral Exact roll roll_perm
  Motion Rotates Rotations on_set injective_on map_extends nodup_cons_parts
  row_sub allperm par_point par_map par_xor par_agree)
variable {d : Job} {F : Frame d} {u : F.Names} {P Q : Rows} {r s : Row} {n : Int}

variable {R W : List Pip} {I : List Nat} {K : List Stamp} {A B C : Pip}
  {h : Bool} {s₀ : Ink} {G H : Panel}

namespace Panel
def initial (d : Job) (i : Col) (h : Bool) (s : Ink) : Panel :=
  ⟨[Pip.start d h s i, Pip.start d h s (nextCol h i), Pip.start d h s (nextCol (!h) i)],[],
    [(h,s)]⟩

def up (d : Job) (A C : Pip) (R : List Pip) (I : List Nat) (K : List Stamp)
    (h : Bool) (s : Ink) : Panel :=
  ⟨A.next d h s :: Pip.start d h s (nextCol h A.col) :: C.next d h s :: R,I,(h,s)::K⟩

def down (d : Job) (A C B : Pip) (R : List Pip) (I : List Nat) (K : List Stamp)
    (h : Bool) (s : Ink) : Panel :=
  ⟨A.next d h s :: B.next d h s :: R,(C.width+1)::I,(h,s)::K⟩

theorem seed (d : Job) (i : Col) (h : Bool) (s : Ink) : Built d (initial d i h s) := by
  intro P Q x y
  obtain _|⟨u,_|⟨v,_|⟨w,L⟩⟩⟩ := P <;> simp [initial] at x
  have j : Q=[] := length_eq_zero_iff.mp y.symm
  subst L Q
  let a := (Pip.start d h s i).fix u
  let b := (Pip.start d h s (nextCol h i)).fix v
  let c := (Pip.start d h s (nextCol (!h) i)).fix w
  have z : score [(h,s)] = (fun f => f h s) := by funext; simp [score]
  simp only [initial,z]
  exact Build.seed (A:=a) (B:=b) (C:=c) ⟨rfl,rfl⟩ rfl rfl rfl

theorem Built.up (w : Built d ⟨A::C::R,I,K⟩) (t : C.col = nextCol (!h) A.col)
    (s : Ink) : Built d (Panel.up d A C R I K h s) := by
  intro P Q x y
  obtain _|⟨u,_|⟨v,_|⟨z,P⟩⟩⟩ := P <;> simp [Panel.up] at x
  have k := w (u::z::P) Q (by simp [x]) y
  let b := (Pip.start d h s (nextCol h A.col)).fix v
  change Build d (A.fix u::C.fix z::wire R P) _ (pile (A.width::C.width::widths R) _ ++ _) at k
  have j := k.rise (h:=h) (l:=s) (B:=b) ⟨rfl,t⟩ rfl
  apply j.perm
  simp only [Panel.up,widths,map_cons,pile_cons,Pip.next,Pip.start,Pip.fix,
    b,replicate_succ,replicate_zero]
  apply perm_iff_count.mpr
  intro r
  simp only [count_append,count_cons,count_nil]
  omega

theorem Built.down (w : Built d ⟨A::C::B::R,I,K⟩) (t : C.col = nextCol (!h) A.col)
    (g : B.col = nextCol h A.col) (z : C.power = -load d h C.col s₀) :
    Built d (Panel.down d A C B R I K h s₀) := by
  intro P Q x y
  obtain _|⟨u,_|⟨v,P⟩⟩ := P <;> simp [Panel.down] at x
  obtain _|⟨a,Q⟩ := Q <;> simp [Panel.down] at y
  have k := w (u::a::v::P) Q (by simp [x]) y
  change Build d (A.fix u::C.fix a::B.fix v::wire R P) _
    (pile (A.width::C.width::B.width::widths R) _ ++ _) at k
  have j := k.fall (h:=h) (l:=s₀) ⟨g,t⟩ z
  apply j.perm
  simp only [Panel.down,widths,map_cons,pile_cons,Pip.next,Pip.fix,replicate_succ]
  apply perm_iff_count.mpr
  intro r
  simp only [count_append,count_cons,count_nil]
  omega
end Panel

end Crown.Frame
