import Class12.Expansion
import Class12.Euler
import Class21.Charges

/-!
Number the letters of the common expansion. The same numbering gives
two partitions into positively read pentagons and cancelling pairs.
The two-letter rows are always rotated to begin with a positive letter.
-/
namespace Class21
open List
open Class12 (D Row Rows Paint par par_perm Integral Exact roll roll_perm
  Line line_append prefix_paint map_extends)

abbrev Names := D → Label
def plain (u : Names) (e : D) : L := (u e).2
def twin (s : I) := [pos s, neg s]
def Shape (r : List L) := (∃ s, r = pent s) ∨ (∃ s, r = twin s)
def Face (u : Names) (r : Row) : Prop :=
  ∃ g w, Shape w ∧ r.map u = trace g w

noncomputable def fee : List Label → Int
  | (g,x) :: _ :: _ :: _ :: _ :: [] => toll g x.1
  | _ => 0
noncomputable def bill (u : Names) (p : Rows) : Int :=
  (p.map (fun r => fee (r.map u))).sum

variable {u : Names} {x y : Row} {P Q : Rows}

theorem Face.form (h : Face u x) :
    Shape (x.map (plain u)) ∧ ∃ g, x.map u = trace g (x.map (plain u)) := by
  obtain ⟨g,w,f,e⟩ := h
  have eq : x.map (plain u) = w := by
    rw [show plain u = Prod.snd ∘ u from rfl, ← map_map,e,trace_letters]
  exact ⟨eq.symm ▸ f,g,by rw [eq,e]⟩

theorem Shape.nodup {w} (h : Shape w) : w.Nodup := by
  rcases h with ⟨s,rfl⟩ | ⟨s,rfl⟩
  · exact (by decide : ∀ i, (pent i).Nodup) s
  · exact (by decide : ∀ i, (twin i).Nodup) s

theorem Face.distinct (h : Face u x) : (x.map u).Nodup := by
  have a : ((x.map u).map Prod.snd).Nodup := by
    rw [map_map]
    exact h.form.1.nodup
  exact a.of_map _ (fun _ _ h e => h (congrArg Prod.snd e))

theorem Face.len (h : Face u x) : x.length = 5 ∨ x.length = 2 := by
  have l := h.form.1
  rw [← length_map (f:=plain u)]
  rcases l with ⟨_,e⟩ | ⟨_,e⟩
  · left; rw [e]; rfl
  · right; rw [e]; rfl

theorem shared {w : List L} {g h : K} {a : Label} (nd : w.Nodup)
    (e : a ∈ trace g w) (f : a ∈ trace h w) : g = h := by
  induction w generalizing g h with
  | nil => simp [trace] at e
  | cons l w ih =>
    have miss {k z : K} : (k,l) ∉ trace z w := by
      intro bad
      have b := mem_map_of_mem (f:=Prod.snd) bad
      rw [trace_letters] at b
      exact (nodup_cons.mp nd).1 b
    rw [trace,mem_cons] at e f
    rcases e with rfl|e
    · exact congrArg Prod.fst (f.resolve_right miss)
    rcases f with rfl|f
    · exact (miss e).elim
    exact step_inj l (ih (nodup_cons.mp nd).2 e f)

theorem Face.same (a : Face u x) (b : Face u y) {i} (hx : i ∈ x) (hy : i ∈ y)
    (eq : x.map (plain u) = y.map (plain u)) : x.map u = y.map u := by
  obtain ⟨g,eg⟩ := a.form.2
  obtain ⟨h,eh⟩ := b.form.2
  rw [← eq] at eh
  have m : u i ∈ trace g (x.map (plain u)) := eg ▸ mem_map_of_mem hx
  have n : u i ∈ trace h (x.map (plain u)) := eh ▸ mem_map_of_mem hy
  rw [eg,eh,shared a.form.1.nodup m n]

theorem canonical {z n} (h : Lift z n) (h' : x.map u = z) :
    ∃ y : Row, y.Perm x ∧ Face u y ∧ fee (y.map u) = n ∧
      ∀ X V, Integral X V x → Integral X V y := by
  cases h with
  | pentagon g s =>
    exact ⟨x,.refl _,⟨g,pent s,.inl ⟨s,rfl⟩,h'⟩,by rw [h']; rfl,fun _ _ e => e⟩
  | bigon g l =>
    rcases l with ⟨s,_|_⟩
    · obtain _|⟨a,_|⟨b,_|⟨c,r⟩⟩⟩ := x <;> simp [trace] at h'
      refine ⟨[b,a],.swap ..,⟨step g (neg s),twin s,.inr ⟨s,rfl⟩,?_⟩,rfl,?_⟩
      · rw [map_cons,map_cons,h'.1,h'.2]
        change _ = (step g (neg s),pos s) :: trace (step (step g (neg s)) (bar (neg s))) [neg s]
        rw [undo]; rfl
      · simp [Integral,roll]; grind
    · exact ⟨x,.refl _,⟨g,twin s,.inr ⟨s,rfl⟩,h'⟩,by rw [h']; rfl,fun _ _ e => e⟩

theorem extract {w n} (h : Grow Lift [] w n) (A : Row) (hv : A.map u = w) :
    ∃ P : Rows, (∀ p ∈ P, Face u p) ∧ A.Perm P.flatten ∧ bill u P = n ∧
      ∀ X V, (∀ p ∈ P, par X p = false) → (∃ t, Line X V false A t) →
        ∀ p ∈ P, Integral X V p := by
  generalize hu : ([] : List Label) = start at h
  induction h generalizing A with
  | refl =>
    obtain rfl := map_eq_nil_iff.mp (hv.trans hu.symm)
    exact ⟨[],by simp,.nil,rfl,by simp⟩
  | more _ ins ih =>
    obtain ⟨s,t,z,rfl,rfl,hz⟩ := ins
    obtain ⟨g,r,rfl,hg,hr⟩ := map_eq_append_iff.mp hv
    obtain ⟨l,p,rfl,hl,hp⟩ := map_eq_append_iff.mp hg
    obtain ⟨y,yp,fy,feeY,rev⟩ := canonical hz hp
    obtain ⟨P,sq,perm,val,integ⟩ := ih (l++r) (by simp [hl,hr])
    refine ⟨y::P,forall_mem_cons.mpr ⟨fy,sq⟩,?_,?_,?_⟩
    · rw [flatten_cons,append_assoc]
      exact (perm_append_comm_assoc l p r).trans (yp.symm.append perm)
    · change fee (y.map u) + bill u P = _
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

structure MapPair (u : Names) (P Q : Rows) (n : Int) : Prop where
  pos : ∀ p ∈ P, Face u p
  neg : ∀ q ∈ Q, Face u q
  pair : P.flatten.Perm Q.flatten
  distinct : P.flatten.Nodup
  plan : Exact P Q
  value : bill u P - bill u Q = n

def Reduced (u : Names) (P Q : Rows) :=
  ∀ p ∈ P, ∀ q ∈ Q, ∀ e ∈ p, e ∈ q → p.map (plain u) ≠ q.map (plain u)

theorem from_join {n} (h : Join Lift [] [] n) :
    ∃ u P Q, MapPair u P Q n := by
  obtain ⟨w,i,j,e,f,rfl⟩ := h
  let A := Class12.mark (w.map (fun _ => 0))
  obtain ⟨m,nd,_⟩ := Class12.mark_good (w.map (fun _ => 0))
  have len : A.length = w.length := by simpa [A] using congrArg length m
  letI : Inhabited Label := ⟨one,pos 0⟩
  obtain ⟨u,hu⟩ := map_extends A w nd len
  obtain ⟨P,pos,a,p,hp⟩ := extract e A hu
  obtain ⟨Q,neg,b,q,hq⟩ := extract f A hu
  refine ⟨u,P,Q,pos,neg,a.symm.trans b,a.nodup_iff.mp nd,?_,by rw [p,q]⟩
  intro X xp xq
  obtain ⟨V,t,ht⟩ := prefix_paint X false nd
  exact ⟨V,hp X V xp ⟨t,ht⟩,hq X V xq ⟨t,ht⟩⟩

end Class21
