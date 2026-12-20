import Five.Fresh
/-! Matching two lists of triangles by side colors, without assuming
that different paths through the first sphere have different ends. -/
namespace Crown.Frame
open List Col
open Class12 (D Row Rows Paint par par_perm Integral Exact roll roll_perm
  Motion Rotates Rotations on_set injective_on map_extends nodup_cons_parts
  row_sub allperm par_point par_map par_xor par_agree)
variable {d : Job} {F : Frame d} {u : F.Names} {P Q : Rows} {r s : Row} {n : Int}

variable {A B : Rows} {x y : Row} {f : D → D}

variable {v : F.Names}

def signedRows (P Q : Rows) (b : Bool) := if b then P else Q

theorem MapPair.signed_face (m : F.MapPair u P Q n) (b) :
    ∀ r ∈ signedRows P Q b, F.Face u r := by cases b;exact m.neg;exact m.pos

theorem MapPair.signed_subset (m : F.MapPair u P Q n) {b} (h : r ∈ signedRows P Q b) :
    r ⊆ P.flatten := by
  cases b
  · exact Subset.trans (row_sub (show r ∈ Q from h)) m.pair.symm.subset
  · exact row_sub (show r ∈ P from h)

theorem Minimal.orient (m : Minimal u P Q n) (b : Bool) :
    ∃ t, Minimal u (signedRows P Q b) (signedRows P Q (!b)) t := by
  cases b
  · exact ⟨_,m.flip⟩
  · exact ⟨_,m⟩

theorem MapPair.orient (m : F.MapPair u P Q 0) (b : Bool) :
    F.MapPair u (signedRows P Q b) (signedRows P Q (!b)) 0 := by
  cases b
  · change F.MapPair u Q P 0
    simpa only [Int.neg_zero] using m.flip
  · exact m

theorem price_orient (b : Bool) :
    price u (signedRows P Q b) (signedRows P Q (!b)) = price u P Q := by
  cases b
  · exact price_flip _ _ _
  · rfl

structure Chip where
  pos : Bool
  ink : Ink
  line : Row
  deriving DecidableEq, Repr

namespace Chip
variable {a b : Chip}

def present (u : F.Names) (P Q : Rows) (a : Chip) : Prop :=
  a.line ∈ signedRows P Q a.pos ∧ F.label (a.line.map u) = a.ink

def near (u : F.Names) (a b : Chip) (c : Col) : Prop :=
  a.pos = !b.pos ∧ ∃ e ∈ a.line, e ∈ b.line ∧ (u e).1 = c

theorem near.symm {c} (h : near u a b c) : near u b a c := by
  obtain ⟨s,i,l,r,t⟩ := h
  exact ⟨by rw [s,Bool.not_not],i,r,l,t⟩

theorem present.face (a' : present u P Q a) (m : F.MapPair u P Q n) : F.Face u a.line :=
  m.signed_face a.pos _ a'.1

theorem present.found (a' : present u P Q a) (m : F.MapPair u P Q n)
    (hf : F.Separated) : ∃ g, a.line.map u = F.face g a.ink := by
  obtain ⟨g,s,e⟩ := a'.face m
  have eq := a'.2
  rw [e,label_face hf] at eq
  exact ⟨g,eq ▸ e⟩

theorem corresponding (hf : F.Separated) (l : present u P Q a) (r : present v A B b)
    (M : F.MapPair u P Q n) (N : F.MapPair v A B 0) (eq : a.ink = b.ink)
    {i j} (hi : i ∈ a.line) (hj : j ∈ b.line) (id : u i = v j) :
    a.line.map u = b.line.map v := by
  obtain ⟨g,e⟩ := l.found M hf
  obtain ⟨h,f⟩ := r.found N hf
  rw [eq] at e
  have ha : u i ∈ F.face g b.ink := e ▸ mem_map_of_mem hi
  have hb : u i ∈ F.face h b.ink := by rw [id,← f]; exact mem_map_of_mem hj
  rw [e,f]
  suffices g=h by rw [this]
  simp only [face,mem_cons, not_mem_nil,or_false] at ha hb
  rcases ha with ha|ha|ha <;> rw [ha] at hb <;> simp at hb
  · exact hb
  · exact go_cancel hb
  · exact go_cancel (go_cancel hb)

theorem edge_unique (h : F.Face u r)
    {i j} (hi : i ∈ r) (hj : j ∈ r) (eq : (u i).1 = (u j).1) : u i = u j := by
  have k : (r.map (fun i => (u i).1)).Nodup := by
    obtain ⟨g,s,e⟩ := h
    change (r.map (Prod.fst ∘ u)).Nodup
    rw [← map_map,e]
    simp [face]
  exact congrArg u (injective_on k hi hj eq)

end Chip

structure Branch where
  real : Chip
  copy : Chip
  deriving DecidableEq, Repr

namespace Branch
variable {p q : Branch} {L : List Branch}

def lawful (u v : F.Names) (P Q A B : Rows) (p : Branch) : Prop :=
  p.real.present u P Q ∧ p.copy.present v A B ∧ p.real.ink = p.copy.ink

def follows (u v : F.Names) (p q : Branch) : Prop :=
  ∃ c, p.real.near u q.real c ∧ p.copy.near v q.copy c

def span (u v : F.Names) (K : Branch → Prop) : List Branch → Prop
  | [] => True
  | p::L => K p ∧ span u v (fun q => K q ∨ follows u v q p) L

theorem span.propagate {K H : Branch → Prop} (z : span u v K L)
    (first : ∀ p ∈ L, K p → H p)
    (step : ∀ p ∈ L, ∀ q ∈ L, follows u v p q → H q → H p) :
    ∀ p ∈ L, H p := by
  induction L generalizing K with
  | nil => simp
  | cons p L ih =>
    rw [span] at z
    have h := first p mem_cons_self z.1
    rw [forall_mem_cons]
    refine ⟨h,ih z.2 ?_ (fun q hq t ht =>
      step q (mem_cons_of_mem _ hq) t (mem_cons_of_mem _ ht))⟩
    intro q hq y
    exact y.elim (first q (mem_cons_of_mem _ hq))
      (fun f => step q (mem_cons_of_mem _ hq) p mem_cons_self f h)

def agree (u v : F.Names) (p : Branch) : Prop := p.real.line.map u = p.copy.line.map v
def same (p q : Branch) : Prop := (p.real.pos == q.real.pos) = (p.copy.pos == q.copy.pos)

theorem follows.joint (a : follows u v p q)
    (m : F.Face u q.real.line) (e : agree u v q) :
    ∃ i ∈ p.real.line, i ∈ q.real.line ∧ ∃ j ∈ p.copy.line, j ∈ q.copy.line ∧ u i = v j := by
  obtain ⟨c,⟨_,i,h,k,r⟩,_,j,h',k',s⟩ := a
  have l : v j ∈ q.real.line.map u := by rw [e];exact mem_map_of_mem k'
  obtain ⟨t,w,b⟩ := mem_map.mp l
  exact ⟨i,h,k,j,h',k',(Chip.edge_unique m k w (by rw [r,b,s])).trans b⟩

theorem extend (hf : F.Separated) (M : F.MapPair u P Q n) (N : F.MapPair v A B 0)
    (valid : ∀ t ∈ p::L, lawful u v P Q A B t)
    (root : agree u v p) (tree : span u v (fun q => follows u v q p) L) :
    ∀ q ∈ p::L, agree u v q ∧ same q p := by
  have step (a) (ha : a ∈ p::L) (b) (hb : b ∈ p::L) (h : follows u v a b)
      (e : agree u v b ∧ same b p) : agree u v a ∧ same a p := by
    obtain ⟨i,l,_,j,r,_,g⟩ := h.joint ((valid b hb).1.face M) e.1
    obtain ⟨x,y,z⟩ := valid a ha
    refine ⟨Chip.corresponding hf x y M N z l r g,?_⟩
    obtain ⟨_,m,t⟩ := h
    have w := e.2
    unfold same at w ⊢
    rw [m.1,t.1]
    exact (by decide : ∀ a b c d : Bool, (a == b) = (c == d) →
      ((!a) == b) = ((!c) == d)) _ _ _ _ w
  have one : agree u v p ∧ same p p := ⟨root,by simp [same]⟩
  rw [forall_mem_cons]
  exact ⟨one,tree.propagate (fun a ha h => step _ (mem_cons_of_mem _ ha) p mem_cons_self h one)
    (fun _ ha _ hb => step _ (mem_cons_of_mem _ ha) _ (mem_cons_of_mem _ hb))⟩

end Branch
end Crown.Frame
