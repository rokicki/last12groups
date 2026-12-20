import Crown.Funded
/-! A separate layer for every face, with forward arcs of lengths
one through three. Keep the negative of each expense as a cost. -/
namespace Crown.Frame
open List Col
open Class12 (D Row Rows Paint par par_perm Integral Exact roll roll_perm
  Motion Rotates Rotations on_set injective_on map_extends nodup_cons_parts
  row_sub allperm par_point par_map par_xor par_agree)
variable {d : Job} {F : Frame d} {u : F.Names} {P Q : Rows} {r s : Row} {n : Int}

namespace One
open Net (hit)


abbrev Queue := Bounds (Nat × Nat)
def relax (B : Book) (n : Nat) (q : Queue) (e : Arc) :=
  match q[(n,e.src)]? with
  | none => q
  | some cash => improve q (n+e.len,e.dst) (cash-e.cash.pay B)

def layer (B : Book) (n : Nat) (q : Queue) (l : List Arc) :=
  l.foldl (relax B n) q

def scan (B : Book) : List (List Arc) -> Nat -> Queue -> Queue
  | [],_,q => q
  | l::r,n,q => scan B r (n+1) (layer B n q l)

variable {B : Book} {n : Nat} {q : Queue} {e : Arc} {p : Nat × Nat} {x : Int}
  {l : List Arc}

theorem relax_old (z : Covers q p x) (B : Book) (n : Nat) (e : Arc) :
    Covers (relax B n q e) p x := by
  rw [relax];split
  · exact z
  · exact z.stay _ _

theorem relax_new (z : Covers q (n,e.src) x) (B : Book) :
    Covers (relax B n q e) (n+e.len,e.dst) (x-e.cash.pay B) := by
  obtain ⟨u,h,r⟩ := z
  rw [relax,h]
  exact (improve_self _ _ _).mono (by omega)

theorem layer_old (z : Covers q p x) (B : Book) (n : Nat) (l : List Arc) :
    Covers (layer B n q l) p x :=
  fold_cover (fun _ _ u => relax_old u _ _ _) (Or.inl z)

theorem layer_new (z : Covers q (n,e.src) x) (B : Book) (k : e ∈ l) :
    Covers (layer B n q l) (n+e.len,e.dst) (x-e.cash.pay B) := by
  obtain ⟨a,b,rfl⟩ := mem_iff_append.mp k
  rw [layer,foldl_append,foldl_cons]
  exact layer_old (relax_new (layer_old z B n a) B) B n b

theorem scan_old (z : Covers q p x) (B : Book) (n : Nat) (r : List (List Arc)) :
    Covers (scan B r n q) p x := by
  induction r generalizing n q with
  | nil => exact z
  | cons a r ih => exact ih (layer_old z _ _ _) _

theorem scan_append (B : Book) (n : Nat) (q : Queue) (l r : List (List Arc)) :
    scan B (l++r) n q=scan B r (n+l.length) (scan B l n q) := by
  induction l generalizing n q with
  | nil => simp [scan]
  | cons a l ih =>
    rw [cons_append,scan,ih,length_cons,scan,Nat.add_right_comm n 1,Nat.add_assoc]

def layers (m : Catalog) (L : Bans) (p : Place) (n : Nat) :=
  (walk Place.next p n).map (fun g => g.moves m L)

def sweep (B : Book) (s : List (List Arc)) (root : Nat) :=
  scan B s 0 (improve ∅ (0,root) 0)

def circuitTest (B : Book) (s : List (List Arc)) (n : Nat) (root : Nat) :=
  floorTest (sweep B s root) (n,root) ((6-(n:Int))*scale)

def circuits (B : Book) (m : Catalog) (L : Bans) (p : Place) :=
  let s := layers m L p p.w.length
  (p.gate m L).menu.all (fun a =>
    circuitTest B s p.w.length ((p.gate m L).state a))
end One
end Crown.Frame
