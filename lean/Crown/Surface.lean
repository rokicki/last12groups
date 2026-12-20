import Class12.Expansion
import Class12.Euler
import Crown.Data

/-! Triangular diagrams. A numbered edge has identical frame data
in its two faces. The parity invariant records planarity. -/
namespace Crown.Frame
open Col List Class21
open Class12 (D Row Rows Paint par par_perm Integral Exact roll roll_perm
  Line line_append prefix_paint map_extends)

variable {d : Job} (F : Frame d)

structure Separated : Prop where
  short : forall (g : F.G) (i : Col) (n : Int),
    F.go g i n = g -> n = 0 \/ (if d = .C1 then 228 else 52) <= n.natAbs
  different : forall (g : F.G) (i j : Col) (m n : Int),
    i ≠ j -> F.go g i m = F.go g j n -> F.go g i m = g

abbrev Names := D -> F.Edge
def Face (u : F.Names) (r : Row) : Prop := exists g s, r.map u = F.face g s

noncomputable def label (w : List F.Edge) : Ink := by
  classical
  exact if h : exists s, exists g, w = F.face g s then h.choose else .o

noncomputable def bill (u : F.Names) (p : Rows) : Int :=
  (p.map (fun r => entry d (F.label (r.map u)) x)).sum

structure MapPair (u : F.Names) (P Q : Rows) (n : Int) : Prop where
  pos : ∀ p ∈ P, F.Face u p
  neg : ∀ q ∈ Q, F.Face u q
  pair : P.flatten.Perm Q.flatten
  distinct : P.flatten.Nodup
  plan : Exact P Q
  value : F.bill u P - F.bill u Q = n

variable {F}

theorem Separated.unique (h : F.Separated) {g : F.G} {i : Col} {s t : Ink}
    (eq : F.go g i (entry d s i) = F.go g i (entry d t i)) : s=t := by
  have z : F.go g i (entry d s i + -entry d t i) = g := by
    rw [<- F.add,eq,F.add,Int.add_right_neg,F.zero]
  have k := h.short g i _ z
  have b : forall (p : Job) (u v : Ink) (a : Col),
      entry p u a + -entry p v a = 0 \/
        (if p = .C1 then 228 else 52) <= (entry p u a + -entry p v a).natAbs ->
      u=v := by
    intro p u v a
    cases p <;> cases u <;> cases v <;> cases a <;> decide
  exact b d s t i k

theorem label_face (hf : F.Separated) (g : F.G) (s : Ink) :
    F.label (F.face g s) = s := by
  unfold label
  have h : exists t, exists k, F.face g s = F.face k t := ⟨s,g,rfl⟩
  rw [dite_eq_left h]
  obtain ⟨k,e⟩ := h.choose_spec
  generalize h.choose = t at e ⊢
  simp only [face,cons.injEq,Prod.mk.injEq,true_and] at e
  have u := e.2.1
  rw [<- e.1] at u
  exact hf.unique (g := g) (i := y) u.symm

variable {u : F.Names} {a : Row}

theorem canonical (hf : F.Separated) {z n} (h : F.Laws z n) (hv : a.map u = z) :
    exists y : Row, y.Perm a /\ F.Face u y /\ entry d (F.label (y.map u)) x = n /\
      ∀ X V, Integral X V a → Integral X V y := by
  cases h with
  | disk g s =>
    exact ⟨a,.refl _,⟨g,s,hv⟩,by rw [hv,label_face hf],fun _ _ e => e⟩
  | yz g =>
    obtain _|⟨a,_|⟨b,_|⟨c,r⟩⟩⟩ := a <;> simp at hv
    obtain ⟨u1,u2,u3,rfl⟩ := hv
    have l : [c,a,b].map u = F.face g .o := by rw [emptyFace]; simp [u1,u2,u3,zeroWord]
    refine ⟨[c,a,b],(roll_perm [c,a,b]).symm,⟨g,.o,l⟩,?_,?_⟩
    · rw [l,label_face hf]; rfl
    · simp [Integral,roll]; grind
  | zx g =>
    obtain _|⟨a,_|⟨b,_|⟨c,r⟩⟩⟩ := a <;> simp at hv
    obtain ⟨u1,u2,u3,rfl⟩ := hv
    have l : [b,c,a].map u = F.face g .o := by rw [emptyFace]; simp [u1,u2,u3,zeroWord]
    refine ⟨[b,c,a],roll_perm [a,b,c],⟨g,.o,l⟩,?_,?_⟩
    · rw [l,label_face hf]; rfl
    · simp [Integral,roll]; grind

theorem extract (hf : F.Separated) {w n} (h : Grow F.Laws [] w n) (A : Row) (hv : A.map u = w) :
    ∃ P : Rows, (∀ p ∈ P, F.Face u p) ∧ A.Perm P.flatten ∧ F.bill u P = n ∧
      ∀ X V, (∀ p ∈ P, par X p = false) → (∃ t, Line X V false A t) →
        ∀ p ∈ P, Integral X V p := by
  generalize hu : ([] : List F.Edge) = start at h
  induction h generalizing A with
  | refl =>
    obtain rfl := map_eq_nil_iff.mp (hv.trans hu.symm)
    exact ⟨[],by simp,.nil,rfl,by simp⟩
  | more _ ins ih =>
    obtain ⟨s,t,z,rfl,rfl,hz⟩ := ins
    obtain ⟨g,r,rfl,hg,hr⟩ := map_eq_append_iff.mp hv
    obtain ⟨l,p,rfl,hl,hp⟩ := map_eq_append_iff.mp hg
    obtain ⟨y,yp,fy,feeY,rev⟩ := canonical hf hz hp
    obtain ⟨P,sq,perm,val,integ⟩ := ih (l++r) (by simp [hl,hr])
    refine ⟨y::P,forall_mem_cons.mpr ⟨fy,sq⟩,?_,?_,?_⟩
    · rw [flatten_cons,append_assoc]
      exact (perm_append_comm_assoc l p r).trans (yp.symm.append perm)
    · change entry d (F.label (y.map u)) x + F.bill u P = _
      rw [feeY,val,Int.add_comm]
    · intro X V zero hline
      rw [forall_mem_cons] at zero
      obtain ⟨d,hd⟩ := hline
      obtain ⟨c,hc,hd⟩ := line_append.mp hd
      obtain ⟨b,hb,hc⟩ := line_append.mp hc
      have e := hc.finish
      rw [← par_perm yp,zero.1,Bool.xor_false] at e
      subst c
      exact forall_mem_cons.mpr ⟨rev X V hc.integral,
        integ X V zero.2 ⟨_,line_append.mpr ⟨_,hb,hd⟩⟩⟩

theorem from_join (hf : F.Separated) {n} (h : Join F.Laws [] [] n) :
    ∃ u P Q, F.MapPair u P Q n := by
  obtain ⟨w,i,j,e,f,rfl⟩ := h
  let A := Class12.mark (w.map (fun _ => 0))
  obtain ⟨m,nd,_⟩ := Class12.mark_good (w.map (fun _ => 0))
  have len : A.length = w.length := by simpa [A] using congrArg length m
  letI : Inhabited F.Edge := ⟨x,F.unit⟩
  obtain ⟨u,hu⟩ := map_extends A w nd len
  obtain ⟨P,pos,a,p,hp⟩ := extract hf e A hu
  obtain ⟨Q,neg,b,q,hq⟩ := extract hf f A hu
  refine ⟨u,P,Q,pos,neg,a.symm.trans b,a.nodup_iff.mp nd,?_,by rw [p,q]⟩
  intro X xp xq
  obtain ⟨V,t,ht⟩ := prefix_paint X false nd
  exact ⟨V,hp X V xp ⟨t,ht⟩,hq X V xq ⟨t,ht⟩⟩

end Crown.Frame
