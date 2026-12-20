import Five.Motion
import Five.Paint
import Five.Tree

/-! The finite certificate of one 44-face model. The six samples are
only a separation test. All 52 positions are tested for each equation. -/
namespace Crown.Frame
open List Col
open Class12 (D Row Rows Paint par par_perm Integral Exact roll roll_perm
  Motion Rotates Rotations on_set injective_on map_extends nodup_cons_parts
  row_sub allperm par_point par_map par_xor par_agree)
variable {d : Job} {F : Frame d} {u : F.Names} {P Q : Rows} {r s : Row} {n : Int}

namespace Orb

def color (e : D) : Col := if e.1.val = 0 then .x else if e.1.val = 1 then .y else .z

structure Schema where
  faces : List Chip
  marks : Array Nat
  route : Routes

namespace Schema
variable (S : Schema)
def key (i : D) := S.marks[i.2]?.getD 0
def name (h : Relabel) : five.Names := fun i => (color i,point h (S.key i))
def part (k : Bool) := S.faces.filter (fun a => a.pos == k)
def lines (k : Bool) := (S.part k).map Chip.line
def base (a : Chip) := S.key (a.line.headD (0,0))
def datum (a : Chip) := (a.ink,sample (S.base a))

def check (a : Chip) : Bool :=
  match a.line with
  | [i,j,k] => color i == Col.x && color j == Col.y && color k == Col.z &&
      walkTest (S.key i) (S.key j) Col.y a.ink && walkTest (S.key j) (S.key k) Col.z a.ink
  | _ => false

def sum (k : Bool) (f : Ink → α) [Add α] [Zero α] :=
  ((S.part k).map (fun a => f a.ink)).sum

def valid : Prop :=
  S.faces.all S.check ∧
  (S.faces.map S.datum).Nodup ∧
  (S.lines true).flatten.Nodup ∧
  (S.lines false).flatten.Nodup ∧
  ((S.lines true).flatten.all fun i => (S.lines false).flatten.contains i) ∧
  ((S.lines false).flatten.all fun i => (S.lines true).flatten.contains i) ∧
  S.route.valid (S.lines true ++ S.lines false) ∧
  S.sum true (fun t => entry .C5 t Col.x) - S.sum false (fun t => entry .C5 t Col.x) = 0 ∧
  S.sum true (fun t => (cost .C5 t).1) + S.sum false (fun t => (cost .C5 t).1) = 44 ∧
  S.sum true (fun t => (cost .C5 t).2) + S.sum false (fun t => (cost .C5 t).2) = 30

instance : Decidable S.valid := by unfold valid;infer_instance

variable {S} {a b : Chip}
theorem face (h : Relabel) (e : S.check a) :
    a.line.map (S.name h) = five.face (point h (S.base a)) a.ink := by
  unfold check at e
  split at e
  next i j k r =>
    simp only [Bool.and_eq_true,beq_iff_eq] at e
    obtain ⟨⟨⟨⟨p,q⟩,r'⟩,t⟩,u⟩ := e
    simp only [base,r,headD_cons,map_cons,map_nil,name,Frame.face,p,q,r',
      walks h u,walks h t]
  · contradiction

theorem label (k : S.valid) (h : Relabel) (m : a ∈ S.faces) :
    five.label (a.line.map (S.name h)) = a.ink := by
  rw [face h (all_eq_true.mp k.1 _ m),label_face five_sep]

theorem unique (k : S.valid) (h : Relabel) (m : a ∈ S.faces) (n : b ∈ S.faces)
    (e : a.line.map (S.name h) = b.line.map (S.name h)) : a = b := by
  have q : a.ink = b.ink := by rw [← label k h m,← label k h n,e]
  rw [face h (all_eq_true.mp k.1 _ m),face h (all_eq_true.mp k.1 _ n)] at e
  have w : point h (S.base a) = point h (S.base b) :=
    congrArg Prod.snd (cons.inj e).1
  exact injective_on k.2.1 m n (Prod.ext q (sample_eq w))

theorem present (k : S.valid) (h : Relabel) (m : a ∈ S.faces) :
    a.present (S.name h) (S.lines true) (S.lines false) := by
  have e : signedRows (S.lines true) (S.lines false) a.pos = S.lines a.pos := by
    cases a.pos <;> rfl
  refine ⟨e.symm ▸ ?_,label k h m⟩
  exact mem_map_of_mem (mem_filter.mpr ⟨m,beq_iff_eq.mpr rfl⟩)

theorem all_faces (k : S.valid) (h : Relabel) (b : Bool) :
    ∀ r ∈ S.lines b, five.Face (S.name h) r := by
  intro r m
  obtain ⟨a,n,rfl⟩ := mem_map.mp m
  exact ⟨_,_,face h (all_eq_true.mp k.1 _ (mem_filter.mp n).1)⟩

theorem eval (k : S.valid) (h : Relabel) (b : Bool) (f : Ink → α) [Add α] [Zero α] :
    ((S.lines b).map (fun r => f (five.label (r.map (S.name h))))).sum = S.sum b f := by
  unfold lines sum
  rw [map_map]
  congr 1
  exact map_inj_left.mpr fun a m => congrArg f (label k h (mem_filter.mp m).1)

theorem sphere (k : S.valid) (h : Relabel) :
    five.MapPair (S.name h) (S.lines true) (S.lines false) 0 ∧
    price (S.name h) (S.lines true) (S.lines false) = (44,30) := by
  obtain ⟨_,_,p,q,u,v,w,charge,area,nonzero⟩ := (show S.valid from k)
  refine ⟨⟨all_faces k h _,all_faces k h _,?_,p,S.route.exact w,?_⟩,?_⟩
  · exact (perm_ext_iff_of_nodup p q).mpr fun i => ⟨
      fun e => contains_iff_mem.mp (all_eq_true.mp u i e),
      fun e => contains_iff_mem.mp (all_eq_true.mp v i e)⟩
  · unfold bill
    rw [eval k h true (fun t => entry .C5 t Col.x),
      eval k h false (fun t => entry .C5 t Col.x)]
    exact charge
  · unfold price weight2 weight
    rw [eval k h true (fun t => (cost .C5 t).1),eval k h false (fun t => (cost .C5 t).1),
      eval k h true (fun t => (cost .C5 t).2),eval k h false (fun t => (cost .C5 t).2)]
    exact Prod.ext area nonzero

end Schema
end Orb
end Crown.Frame
