import Class12.Cycles
import Class12.Weights

/-!
Mark the four positions of each square. A fixed point of the vertex
rotation forces coincident jumps across two different slots. The only
possibility is the pair 0 and 1, and the following edge is never fixed.
-/
namespace Class12
open List

theorem patch {α : Type} {l : Row} {P : Rows} (nd : (l::P : Rows).flatten.Nodup)
    (f g : D → α) : ∃ h, l.map h = l.map f ∧ ∀ z ∈ P, z.map h = z.map g := by
  let h (e : D) := if e ∈ l then f e else g e
  refine ⟨h,map_inj_left.mpr (fun _ he => ite_eq_left he),?_⟩
  intro r hr
  exact map_inj_left.mpr fun e he =>
    ite_eq_right (fun p => (nodup_cons_parts nd).2.2 e p (row_sub hr he))

theorem assign {α : Type} [Inhabited α] {P : Rows} (nd : P.flatten.Nodup)
    (t : Row → List α) (len : ∀ z ∈ P, z.length = (t z).length) :
    ∃ f, ∀ z ∈ P, z.map f = t z := by
  induction P with
  | nil => exact ⟨fun _ => default,by simp⟩
  | cons z P ih =>
    rw [forall_mem_cons] at len
    obtain ⟨f,hf⟩ := map_extends z _ (nodup_cons_parts nd).1 len.1
    obtain ⟨g,hg⟩ := ih (nodup_cons_parts nd).2.1 len.2
    obtain ⟨h,hz,hP⟩ := patch nd f g
    exact ⟨h,forall_mem_cons.mpr ⟨hz.trans hf,fun r hr => (hP _ hr).trans (hg _ hr)⟩⟩

def slotList : List Slot := [0,1,2,3]
def Slots (P : Rows) (u : D → Slot) := ∀ z ∈ P, z.map u = slotList

theorem slot_assignment {P : Rows} (nd : P.flatten.Nodup) (sq : ∀ z ∈ P, Square z) :
    ∃ u, Slots P u := by
  apply assign nd (fun _ => slotList)
  intro z hz
  obtain ⟨_,_,_,_,rfl,_⟩ := square_form (sq z hz)
  rfl

def offset (k : Slot) : Nat := [0,1,2,19,0][k.val]?.getD 0

theorem inc_injective : ∀ (k : Slot) (x y : L),
    inc x (offset k) = inc y (offset k) → x = y := by decide +kernel

theorem label_slot {u : D → Slot} {z : Row} {t : L} (h : z.map Prod.fst = rel t)
    (m : z.map u = slotList) {e} (he : e ∈ z) :
    e.1 = inc t (offset (u e)) := by
  have a : z.map Prod.fst = z.map ((fun k => inc t (offset k)) ∘ u) := by
    rw [← map_map,m,h]
    exact (by decide : ∀ t, rel t = slotList.map (fun k => inc t (offset k))) t
  exact map_inj_left.mp a e he

theorem slot_diff {P Q : Rows} {u w : D → Slot} (nf : NoFold P Q)
    (sp : ∀ p ∈ P, Square p) (sq : ∀ q ∈ Q, Square q) (hp : Slots P u) (hq : Slots Q w)
    {e : D} (p : e ∈ P.flatten) (q : e ∈ Q.flatten) : u e ≠ w e := by
  obtain ⟨x,hx,ex⟩ := mem_flatten.mp p
  obtain ⟨y,hy,ey⟩ := mem_flatten.mp q
  obtain ⟨s,l⟩ := sp x hx
  obtain ⟨t,r⟩ := sq y hy
  have a := label_slot l (hp x hx) ex
  have b := label_slot r (hq y hy) ey
  intro he
  rw [he] at a
  have st := inc_injective _ s t (a.symm.trans b)
  exact nf x hx y hy e ex ey (l.trans ((congrArg rel st).trans r.symm))

def Follows (m : Bool) (p : Motion) (u : D → Slot) (e : D) :=
  u (p e) = afterSlot (u e) ∧ (p e).1 = inc e.1 (jump m (u e))

theorem square_slots {P : Rows} {p : Motion} {u : D → Slot} (m : Bool)
    (sq : ∀ z ∈ P, Square z) (rot : Rotates p P) (mark : Slots P u)
    {e : D} (he : e ∈ P.flatten) : Follows m p u e := by
  obtain ⟨r,hr,h⟩ := mem_flatten.mp he
  have f := mark r hr
  have g := rot r hr
  obtain ⟨a,b,c,d,rfl,hb,hc,hd⟩ := square_form (sq _ hr)
  simp only [slotList,roll,cons_append,nil_append,map_cons,map_nil,cons.injEq,and_true] at f g
  obtain ⟨fa,fb,fc,fd⟩ := f
  obtain ⟨ga,gb,gc,gd⟩ := g
  have i : ∀ a : L, inc (inc a 1) 1 = inc a 2 ∧
      inc (inc a 2) 17 = inc a 19 ∧ inc (inc a 19) 5 = a := by decide
  have t := i a.1
  simp only [mem_cons,not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · rw [Follows,ga,fa,fb]
    exact ⟨rfl,hb⟩
  · rw [Follows,gb,fb,fc]
    exact ⟨rfl,hc.trans (t.1.symm.trans (by rw [hb]; rfl))⟩
  · rw [Follows,gc,fc,fd]
    exact ⟨rfl,hd.trans (t.2.1.symm.trans (by rw [hc]; rfl))⟩
  · rw [Follows,gd,fd,fa]
    rw [hd]
    exact ⟨rfl,(i _).2.2.symm⟩

def Boundary (m : Bool) (W : List L) : Prop :=
  W ≠ [] ∧ roll W = W.map (fun i => inc i (1 + 4 * exponent m))

theorem rim_slots {B : Row} {q : Motion} {w : D → Slot} {W : List L} {m : Bool}
    (rim : B.map Prod.fst = W) (bd : Boundary m W) (rot : B.map q = roll B)
    (mark : ∀ e ∈ B, w e = 4) {e} (he : e ∈ B) : Follows m q w e := by
  have k : q e ∈ B := (rot ▸ roll_perm B : (B.map q).Perm B).subset (mem_map_of_mem he)
  have g : B.map (Prod.fst ∘ q) =
      B.map ((fun i => inc i (1+4*exponent m)) ∘ Prod.fst) := by
    rw [← map_map,rot,← roll_map,rim,bd.2,← rim,map_map]
  unfold Follows
  rw [mark e he,mark _ k]
  exact ⟨rfl,map_inj_left.mp g _ he⟩


structure Frame {P Q : Rows} {B : Row} (m : Bool) (r : Rotations P (B::Q)) where
  u : D → Slot
  w : D → Slot
  pos : Slots P u
  neg : Slots Q w
  rim : ∀ e ∈ B, w e = 4
  different : ∀ e ∈ P.flatten, u e ≠ w e
  left : ∀ e ∈ P.flatten, Follows m r.p u e
  right : ∀ e ∈ P.flatten, Follows m r.q w e

theorem frame {P Q : Rows} {B : Row} {W : List L} {m : Bool}
    (d : Diagram W P Q B) (nf : NoFold P Q) (bd : Boundary m W)
    (r : Rotations P (B::Q)) : Nonempty (Frame m r) := by
  have nd := r.pair.nodup_iff.mp r.distinct
  obtain ⟨u,hp⟩ := slot_assignment d.distinct d.pos
  obtain ⟨w₀,h₀⟩ := slot_assignment (nodup_cons_parts nd).2.1 d.neg
  obtain ⟨w,k,g⟩ := patch nd (fun _ => (4 : Slot)) w₀
  have rim := map_inj_left.mp k
  have hq : Slots Q w := fun z hz => (g z hz).trans (h₀ z hz)
  refine ⟨u,w,hp,hq,rim,?_,fun _ he => square_slots m d.pos r.pos hp he,?_⟩
  · intro e he
    rcases mem_append.mp (r.pair.subset he : e ∈ B ++ Q.flatten) with hb|hq'
    · rw [rim e hb]
      obtain ⟨p,hm,ep⟩ := mem_flatten.mp he
      have a := mem_map_of_mem (f:=u) ep
      rw [hp _ hm] at a
      intro eq
      rw [eq] at a
      exact (by decide : (4 : Slot) ∉ slotList) a
    · exact slot_diff nf d.pos d.neg hp hq he hq'
  · intro e he
    have rr := forall_mem_cons.mp r.neg
    rcases mem_append.mp (r.pair.subset he : e ∈ B ++ Q.flatten) with hb|hq'
    · exact rim_slots d.rim bd rr.1 rim hb
    · exact square_slots m d.neg rr.2 hq hq'

def Short (s v : Motion) (a : D → Slot) (e : D) : Prop :=
  v e = e → (a e = 0 ∨ a e = 1) ∧ v (s e) ≠ s e

namespace Frame
variable {P Q : Rows} {B : Row} {m : Bool} {r : Rotations P (B::Q)} (f : Frame m r)

theorem jumps_match {e} (h : e ∈ P.flatten) (he : r.v e = e) :
    jump m (f.u e) = jump m (f.w e) := by
  have link := r.link e h
  rw [he] at link
  have k := (f.left e h).2.symm.trans ((congrArg Prod.fst link).trans (f.right e h).2)
  exact (by decide +kernel : ∀ (m : Bool) (x : L) (a b : Slot),
    inc x (jump m a) = inc x (jump m b) → jump m a = jump m b) m _ _ _ k

theorem short {e} (h : e ∈ P.flatten) :
    Short r.p r.v f.u e ∧ Short r.q r.v f.w e := by
  have key (he : r.v e = e) :
      ((f.u e = 0 ∧ f.w e = 1) ∨ (f.u e = 1 ∧ f.w e = 0)) ∧
      r.v (r.p e) ≠ r.p e ∧ r.v (r.q e) ≠ r.q e := by
    obtain ⟨a,b⟩ := slot_limit m _ _ (f.different e h) (f.jumps_match h he)
    have link := r.link e h
    rw [he] at link
    have no : r.v (r.p e) ≠ r.p e := by
      intro fixed
      have j := f.jumps_match (on_set r.pp h) fixed
      rw [(f.left e h).1,link,(f.right e h).1] at j
      exact b j
    exact ⟨a,no,by rwa [← link]⟩
  constructor
  · intro he
    exact ⟨(key he).1.imp And.left And.left,(key he).2.1⟩
  · intro he
    exact ⟨(key he).1.symm.imp And.right And.right,(key he).2.2⟩
end Frame

end Class12
