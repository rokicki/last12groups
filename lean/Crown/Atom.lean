import Crown.Palette
/-! Non-four stars can be enumerated one face at a time. A face
records the marks on both sides. -/
namespace Crown.Frame
open List Col
open Class12 (D Row Rows Paint par par_perm Integral Exact roll roll_perm
  Motion Rotates Rotations on_set injective_on map_extends nodup_cons_parts
  row_sub allperm par_point par_map par_xor par_agree)
variable {d : Job} {F : Frame d} {u : F.Names} {P Q : Rows} {r s : Row} {n : Int}


structure Atom where
  pos : Bool
  left : Bool
  val : Tone
  right : Bool
  deriving DecidableEq, Hashable, Inhabited, Repr

def Atom.dot (p : Atom) : Dot := ⟨p.val,p.left⟩

def atoms (i : Col) (h : Bool) : List Atom :=
  (inks.map (fun s => ⟨h,false,.one s,false⟩)) ++
  ((doubles (nextCol h i)).map (fun s => ⟨h,true,s,false⟩)) ++
  ((doubles (nextCol (!h) i)).map (fun s => ⟨h,false,s,true⟩))

def adj (i : Col) (a b : Atom) :=
  b.pos == !a.pos && a.right == b.left &&
    (if a.right then a.val.flip i == b.val else apart a.val b.val)

def Atom.weight (d : Job) (i : Col) (a : Atom) :=
  load d a.pos i a.val.first + load d a.pos i a.val.last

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

def atom (T : Net F) (a : Ray) : Atom :=
  ⟨a.2,T.val a.rev==4,T.offer a,T.val (T.spin a).rev==4⟩
def chain (T : Net F) (a : Ray) := (T.ring a).map T.atom

theorem atom_mem (ha : T.ok a) (e : T.val a≠4) :
    T.atom a ∈ atoms (T.base a) a.2 := by
  by_cases v : T.val a.rev=4
  · have u : T.val (T.spin a).rev ≠ 4 :=
      fun h => one_small ha.side h ((congrArg deg (next_vertex ha)).trans v)
    have k := double_at ha (T.touch_far a) v
    rw [home_color ha.rev,across] at k
    unfold atoms
    apply mem_append_left
    apply mem_append_right
    refine mem_map.mpr ⟨_,k,?_⟩
    simp [atom,v,u]
  by_cases u : T.val (T.spin a).rev=4
  · have k := double_at ha (r:=T.home (T.side a)) (Or.inr (Or.inl rfl)) u
    have y : T.base (T.side a) = nextCol (!a.2) (T.base a) := by
      rw [side_base ha];cases a.2 <;> rfl
    rw [home_color ha.side,y] at k
    unfold atoms
    apply mem_append_right
    refine mem_map.mpr ⟨_,k,?_⟩
    simp [atom,v,u]
  apply mem_append_left
  apply mem_append_left
  exact mem_map.mpr ⟨_,in_inks (T.ink a),by
    simp [atom,v,u,offer_plain (a:=a) ⟨⟨e,v⟩,u⟩]⟩

theorem adj_mem (ha : T.ok a) (e : T.val a≠4) :
    adj (T.base a) (T.atom a) (T.atom (T.spin a)) := by
  simp only [adj,atom,spin_snd,beq_self_eq_true,Bool.true_and,beq_iff_eq]
  split
  next h =>
    rw [offer_after ha h,offer_ahead ha h,flip_twin,mate_mate,twin_swap,beq_self_eq_true]
  next h =>
    have g := free_apart ha.spin ⟨fun u => e ((spin_val ha).symm.trans u),h⟩
    rwa [offer_across ha,apart_swap] at g
end


end Net
end Crown.Frame
