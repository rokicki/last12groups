import Crown.Extra

/-! A numerical description of a filling, valid for arbitrary
rim names and arbitrary names chosen for new interior vertices. -/
namespace Crown.Frame
open List Col
open Class12 (D Row Rows Paint par par_perm Integral Exact roll roll_perm
  Motion Rotates Rotations on_set injective_on map_extends nodup_cons_parts
  row_sub allperm par_point par_map par_xor par_agree)
variable {d : Job} {F : Frame d} {u : F.Names} {P Q : Rows} {r s : Row} {n : Int}


structure Pip where
  col : Col
  power : Int
  width : Nat
  deriving DecidableEq, Inhabited, Repr

structure Panel where
  rim : List Pip
  core : List Nat
  bills : List Stamp
  deriving DecidableEq, Inhabited, Repr

def Pip.start (d : Job) (h : Bool) (s : Ink) (i : Col) : Pip := ⟨i,load d h i s,1⟩
def Pip.next (A : Pip) (d : Job) (h : Bool) (s : Ink) : Pip :=
  ⟨A.col,A.power+load d h A.col s,A.width+1⟩
def Pip.fix (A : Pip) (r : Row) : Port := ⟨A.col,r,A.power⟩

def wire := zipWith Pip.fix

def pile (I : List Nat) (P : Rows) := (zipWith replicate I P).flatten

def widths (R : List Pip) := R.map Pip.width

def Panel.Built (d : Job) (G : Panel) :=
  ∀ P Q : Rows, G.rim.length = P.length -> G.core.length = Q.length ->
    Build d (wire G.rim P) (score G.bills)
      (pile (widths G.rim) P ++ pile G.core Q)

variable {R W : List Pip} {I : List Nat} {K : List Stamp} {G H : Panel}

theorem Build.perm {R : List Port} {f : Account} (b : Build d R f P) (p : P.Perm Q) :
    Build d R f Q := by
  intro F S J L x y z
  obtain ⟨V,I,g,t,h,l⟩ := b S J L x y z
  exact ⟨V,I,g,t,h,l.trans (p.append_right _)⟩

@[simp] theorem pile_cons {i : Nat} :
    pile (i::I) (r::P) = replicate i r ++ pile I P := by simp [pile]

theorem pile_app {J : List Nat} (h : I.length=P.length) :
    pile (I++J) (P++Q) = pile I P ++ pile J Q := by
  rw [pile,zipWith_append h,flatten_append];rfl

theorem Panel.Built.turn (g : Built d ⟨R++W,I,K⟩) : Built d ⟨W++R,I,K⟩ := by
  intro A B x y
  obtain ⟨L,M,rfl,h,t⟩ := split_lists (A:=W) (B:=R) x
  have w := g (M++L) B (by simp [h,t]) y
  change Build d (wire (R++W) _) _ (pile (widths (R++W)) _ ++ _) at w
  change Build d (wire (W++R) _) _ (pile (widths (W++R)) _ ++ _)
  rw [wire,zipWith_append t,widths,map_append,pile_app (by simpa using t)] at w
  rw [wire,zipWith_append h,widths,map_append,pile_app (by simpa using h)]
  exact w.turn.perm (perm_append_comm.append_right _)

theorem Panel.Built.move (g : Built d G) (i : Nat) :
    Built d {G with rim := pivot i G.rim} := by
  have k : Built d ⟨G.rim.take i ++ G.rim.drop i,G.core,G.bills⟩ := by
    rw [take_append_drop]; exact g
  exact k.turn

end Crown.Frame
