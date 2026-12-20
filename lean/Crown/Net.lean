import Crown.Rings
import Class12.Slots

/-! A triangulation equipped with its rotations and labels.
Vertex lists contain the incoming edges. For e in a vertex list,
the intermediate outgoing edge is q(e) = p(v(e)). -/
namespace Crown.Frame
open List Col
open Class12 (D Row Rows Paint par par_perm Integral Exact roll roll_perm
  Motion Rotates Rotations on_set injective_on map_extends nodup_cons_parts
  row_sub allperm par_point par_map par_xor par_agree)
variable {d : Job} {F : Frame d} {u : F.Names} {P Q : Rows} {r s : Row} {n : Int}


def Colored (u : F.Names) (P : Rows) (a : D -> Ink) :=
  ∀ r ∈ P, ∀ i ∈ r, a i = F.label (r.map u)

theorem colored (u : F.Names) (nd : P.flatten.Nodup) :
    ∃ a, Colored u P a := by
  letI : Inhabited Ink := ⟨.o⟩
  obtain ⟨a,h⟩ := Class12.assign nd (fun r => r.map (fun _ => F.label (r.map u)))
    (by intro r _; rw [length_map])
  exact ⟨a,fun r hr => map_inj_left.mp (h r hr)⟩

structure Net (F : Frame d) where
  u : F.Names
  P : Rows
  Q : Rows
  n : Int
  m : Minimal u P Q n
  hf : F.Separated
  rot : Rotations P Q
  a : D -> Ink
  b : D -> Ink
  ca : Colored u P a
  cb : Colored u Q b

theorem net (M : Minimal u P Q n) (hf : F.Separated) :
    ∃ T : Net F, T.u = u ∧ T.P = P ∧ T.Q = Q ∧ T.n = n := by
  obtain ⟨R⟩ := Class12.rotations M.pair M.distinct
  obtain ⟨a,ca⟩ := colored u M.distinct
  obtain ⟨b,cb⟩ := colored u (M.pair.nodup_iff.mp M.distinct)
  exact ⟨⟨u,P,Q,n,M,hf,R,a,b,ca,cb⟩,rfl,rfl,rfl,rfl⟩

theorem turn (hf : F.Separated) {p : Motion} {c : D -> Ink}
    (t : Colored u P c) (h : ∀ r ∈ P, F.Face u r) (v : Rotates p P)
    {i} (e : i ∈ P.flatten) :
    p (p (p i)) = i ∧ c (p i) = c i ∧
    (u (p i)).1 = succ (u i).1 ∧
    (u (p i)).2 = F.go (u i).2 (succ (u i).1) (entry d (c i) (succ (u i).1)) := by
  obtain ⟨r,m,k⟩ := mem_flatten.mp e
  obtain ⟨a,b,l,g,s,rfl,U,W,Z,val⟩ := (h r m).raw
  have p0 := v _ m
  have z := t _ m
  rw [val,label_face hf] at z
  simp only [forall_mem_cons,not_mem_nil,false_implies,implies_true,and_true] at z
  simp only [map_cons,map_nil,roll,cons_append,nil_append,cons.injEq,and_true] at p0
  obtain ⟨p1,p2,p3⟩ := p0
  obtain ⟨i1,i2,i3⟩ := z
  have q : F.go (F.go (F.go g y (entry d s y)) Col.z (entry d s Col.z)) x (entry d s x) = g := by
    have r := F.row (F.go g x (-(entry d s x))) s
    rw [F.add,Int.add_left_neg,F.zero] at r
    rw [r,F.add,Int.add_left_neg,F.zero]
  simp only [mem_cons,not_mem_nil,or_false] at k
  rcases k with rfl|rfl|rfl <;> simp only [p1,p2,p3,i1,i2,i3,U,W,Z,succ,q,and_self]

namespace Net
variable (T : Net F)

abbrev E := T.P.flatten
abbrev p := T.rot.p
abbrev q := T.rot.q
abbrev v := T.rot.v
abbrev Z := T.rot.Z
def start (i : D) := (T.u i).1
def stop (i : D) := succ (T.start i)
def pt (i : D) := (T.u i).2

variable {T} {i j : D}

theorem basic (h : i ∈ T.E) :
    T.p (T.p (T.p i)) = i ∧ T.a (T.p i) = T.a i ∧
    T.start (T.p i) = T.stop i ∧
    T.pt (T.p i) = F.go (T.pt i) (T.stop i) (entry d (T.a i) (T.stop i)) :=
  turn T.hf T.ca T.m.pos T.rot.pos h

theorem other (h : i ∈ T.E) :
    T.q (T.q (T.q i)) = i ∧ T.b (T.q i) = T.b i ∧
    T.start (T.q i) = T.stop i ∧
    T.pt (T.q i) = F.go (T.pt i) (T.stop i) (entry d (T.b i) (T.stop i)) :=
  turn T.hf T.cb T.m.neg T.rot.neg (T.m.pair.subset h)

end Net
end Crown.Frame
