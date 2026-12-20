import Crown.Lowest
/-! A table of costs indexed by length, state and height. -/
namespace Crown.Frame
open List Col
open Class12 (D Row Rows Paint par par_perm Integral Exact roll roll_perm
  Motion Rotates Rotations on_set injective_on map_extends nodup_cons_parts
  row_sub allperm par_point par_map par_xor par_agree)
variable {d : Job} {F : Frame d} {u : F.Names} {P Q : Rows} {r s : Row} {n : Int}

namespace One
open Net (hit)

namespace Ways
variable {i j k m n : Nat} {a b : Road} {p q l r g : List Road}

abbrev Index := Std.HashMap (Nat × Nat) (List Road)
abbrev Level := Bounds (Nat × Int)
abbrev Levels := List Level

def edgeKey (a : Road) := (a.src,a.len)
def edges (g : List Road) : Index := indexBy edgeKey g
def adjacent (G : Index) (i n : Nat) := choices G (i,n)
def cap (n : Nat) := (30-max 12 (2*(n:Int)-2))*rateUnit
def goal (m : Nat) := (30-2*(m:Int))*rateUnit

def lower (bound : Int) (h c : Int) (m : Level) (e : Road) : Level :=
  let t := c + e.loss
  let z := h + e.step
  if t<bound ∧ 0≤z then improve m (e.dst,z) t else m

def extend (G : Index) (k : Nat) (bound : Int) (A B : Level) :=
  A.toList.foldl (fun m u =>
    (adjacent G u.1.1 k).foldl (lower bound u.1.2 u.2) m) B

def get (t : Levels) (n : Nat) : Level := t.getD n ∅
def finish (G : Index) (n : Nat) (t : Levels) : Level :=
  let first := extend G 1 (cap n) (get t (n-1)) ∅
  let second := if 2≤n then extend G 2 (cap n) (get t (n-2)) first else first
  if 3≤n then extend G 3 (cap n) (get t (n-3)) second else second

def tab (G : Index) (i : Nat) : Nat -> Levels
  | 0 => [improve ∅ (i,0) 0]
  | n+1 =>
    let t := tab G i n
    t++[finish G (n+1) t]

def half (G : Index) (i : Nat) := tab G i 15

def join (A C : Levels) (m u : Nat) :=
  let v := get C (2*m-u)
  (get A u).toList.all (fun p => floorTest v p.1 (goal m-p.2))

def testRoot (G H : Index) (i : Nat) :=
  let A := half G i
  let C := half H i
  (range 9).all fun d =>
    let m := d+6
    join A C m (m-1) && join A C m m && join A C m (m+1)

def starts (g : List Road) := distinct ((g.filter (fun e => decide (0≤e.step))).map Road.src)

def longTest (g : List Road) :=
  let G := edges g
  let H := edges (back g)
  let z := Std.HashSet.ofList (starts (back g))
  (starts g).all fun i => !z.contains i || testRoot G H i

def allHigh (B : Book) := highPrices B && longTest (roads B)

variable {A R : Level} {G : Index} {s : Nat × Int} {x y u v : Int}

theorem lower_old (w : Covers A s x) (a : Road) (c h b : Int) :
    Covers (lower b h c A a) s x := by
  rw [lower];split
  · exact w.stay _ _
  · exact w

theorem extend_old (w : Covers R s x) (G : Index) (k : Nat) (c : Int) (A : Level) :
    Covers (extend G k c A R) s x :=
  fold_cover (fun _ _ h => fold_cover (fun _ _ d => lower_old d _ _ _ _) (Or.inl h)) (Or.inl w)

theorem extend_new (w : Covers A (a.src,u) x) (e : a ∈ g)
    (h : 0 ≤ u+a.step) (c : x+a.loss < v) (R : Level) :
    Covers (extend (edges g) a.len v A R) (a.dst,u+a.step) (x+a.loss) := by
  obtain ⟨d,z,f⟩ := w.listing
  have m : a ∈ adjacent (edges g) a.src a.len := index_mem edgeKey e
  refine fold_cover (fun _ _ h => fold_cover (fun _ _ k => lower_old k _ _ _ _) (Or.inl h))
    (Or.inr ⟨_,z,fun n => ?_⟩)
  refine fold_cover (fun _ _ k => lower_old k _ _ _ _) (Or.inr ⟨_,m,fun r => ?_⟩)
  change Covers (lower v u d r a) _ _
  rw [lower,ite_eq_left (And.intro (show d+a.loss<v by omega) h)]
  exact (improve_self _ _ _).mono (by omega)

end Ways
end One
end Crown.Frame
