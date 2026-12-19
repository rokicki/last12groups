import Class21.Cancel
import Class12.Slots

/-!
Oriented darts before eliminating bigons. A dart is an occurrence
of an incoming edge in the oriented boundary of a face. F goes to
the next occurrence, H to the opposite one. Applying F and then H turns at a vertex.
-/
namespace Class21
open List
open Class12 (D Rows Row Motion Rotations Rotates roll roll_map roll_perm
  on_set injective_on assign euler rotations)

abbrev Cell := Fin 7
def good (k : Cell) : Bool := k.val < 5
def nextC (k : Cell) : Cell := if good k then (if k=4 then 0 else k+1)
  else if k=5 then 6 else 5
def prevC (k : Cell) : Cell := if good k then (if k=0 then 4 else k-1)
  else if k=5 then 6 else 5

def ink (s : I) (k : Cell) : L :=
  match k.val with
  | 0 => pos s
  | 1 => pos (s+2)
  | 2 => neg (s+1)
  | 3 => neg s
  | 4 => neg (s+3)
  | 5 => pos s
  | _ => neg s

def cells (r : Row) : List Cell :=
  if r.length = 5 then [0,1,2,3,4] else [5,6]
def Painted (P : Rows) (c : D → Cell) :=
  ∀ r ∈ P, r.map c = cells r

variable {P Q : Rows} {u : Names} {c w : D → Cell} {n : Int}

theorem painted (h : ∀ r ∈ P, Face u r) (nd : P.flatten.Nodup) :
    ∃ c, Painted P c := by
  apply assign nd cells
  intro r hr
  rcases (h r hr).len with e|e <;> simp [cells,e]

def textOf (s : I) (k : Cell) := if good k then pent s else twin s

theorem cell_info {r : Row} (hr : Face u r) (hc : r.map c = cells r)
    {e} (he : e ∈ r) : ∃ s,
      r.map (plain u) = textOf s (c e) ∧ plain u e = ink s (c e) := by
  rcases hr.form.1 with ⟨s,hs⟩|⟨s,hs⟩
  · have len : r.length = 5 := by rw [← length_map (f:=plain u),hs]; rfl
    simp only [cells,len,ite_true] at hc
    have g : good (c e) := by
      have m := mem_map_of_mem (f:=c) he
      rw [hc] at m
      exact (by decide : ∀ i ∈ [0,1,2,3,4], good i) _ m
    have eq : r.map (plain u) = r.map (ink s ∘ c) := by
      rw [← map_map,hc,hs]; rfl
    exact ⟨s, by simp [textOf,g,hs],map_inj_left.mp eq _ he⟩
  · have len : r.length = 2 := by rw [← length_map (f:=plain u),hs]; rfl
    simp [cells,len] at hc
    have g : good (c e) = false := by
      have m := mem_map_of_mem (f:=c) he
      rw [hc] at m
      exact (by decide : ∀ i ∈ [5,6], good i = false) _ m
    have eq : r.map (plain u) = r.map (ink s ∘ c) := by
      rw [← map_map,hc,hs]; rfl
    exact ⟨s, by simp [textOf,g,hs],map_inj_left.mp eq _ he⟩

theorem different (d : MapPair u P Q n) (nf : Reduced u P Q)
    (pc : Painted P c) (qc : Painted Q w) {e} (he : e ∈ P.flatten) :
    c e ≠ w e := by
  obtain ⟨x,hx,ex⟩ := mem_flatten.mp he
  obtain ⟨y,hy,ey⟩ := mem_flatten.mp (d.pair.subset he)
  obtain ⟨s,p,a⟩ := cell_info (d.pos x hx) (pc x hx) ex
  obtain ⟨t,q,b⟩ := cell_info (d.neg y hy) (qc y hy) ey
  intro eq
  rw [eq] at p a
  have st : s=t :=
    (by decide : ∀ i j k, ink i k = ink j k → i = j) s t _ (a.symm.trans b)
  exact nf x hx y hy _ ex ey (by rw [p,q,st])

theorem follow {p : Motion} (h : ∀ r ∈ P, Face u r) (pc : Painted P c)
    (rot : Rotates p P) {e} (he : e ∈ P.flatten) :
    c (p e) = nextC (c e) ∧
    ∃ s, plain u e = ink s (c e) ∧ plain u (p e) = ink s (c (p e)) := by
  obtain ⟨r,hr,er⟩ := mem_flatten.mp he
  have f := h r hr
  have hc := pc r hr
  have g := rot r hr
  have eq : r.map (c ∘ p) = r.map (nextC ∘ c) := by
    rw [← map_map,← map_map,g,← roll_map,hc]
    unfold cells; split <;> rfl
  have ep : p e ∈ r := (g ▸ roll_perm r : (r.map p).Perm r).subset (mem_map_of_mem er)
  obtain ⟨s,es,a⟩ := cell_info f hc er
  obtain ⟨t,et,b⟩ := cell_info f hc ep
  have st : s = t := by
    have E := es.symm.trans et
    exact (by decide : ∀ i j k l, textOf i k = textOf j l → i=j) s t _ _ E
  exact ⟨map_inj_left.mp eq _ er,s,a,st.symm ▸ b⟩

theorem ordinary_count (h : ∀ r ∈ P, Face u r) (pc : Painted P c) :
    3*(P.flatten.filter (good ∘ c)).length + 10*P.length = 5*P.flatten.length := by
  induction P with
  | nil => rfl
  | cons x P ih =>
    rw [forall_mem_cons] at h
    rw [Painted,forall_mem_cons] at pc
    have n := ih h.2 pc.2
    have L : (x.filter (good ∘ c)).length = ((cells x).filter good).length := by
      rw [← pc.1,filter_map,length_map]
    rw [flatten_cons,filter_append,length_append,L,length_cons,length_append]
    rcases h.1.len with l|l
    · have m : ((cells x).filter good).length = 5 := by rw [cells,l]; rfl
      omega
    · have m : ((cells x).filter good).length = 0 := by rw [cells,l]; rfl
      omega

def lap {A : Type} (f : A → A) (x : A) (b : Bool) : Prop :=
  if b then f (f (f (f (f x)))) = x else f (f x) = x

theorem lap_inv {A} {f g : A → A} (h : ∀ x, g (f x) = x) {x b}
    (s : lap f x b) : lap g x b := by
  cases b
  · change f (f x) = x at s
    exact (show x = g (g x) from by simpa [h] using congrArg (fun a => g (g a)) s).symm
  · change f (f (f (f (f x)))) = x at s
    exact (show x = g (g (g (g (g x)))) from by
      simpa [h] using congrArg (fun a => g (g (g (g (g a))))) s).symm

theorem laps {p : Motion} (h : ∀ x ∈ P, Face u x) (a : Painted P c)
    (r : Rotates p P) {e} (he : e ∈ P.flatten) : lap p e (good (c e)) := by
  obtain ⟨x,hx,ex⟩ := mem_flatten.mp he
  have f := (h x hx).len
  have m := a x hx
  have g := r x hx
  obtain _|⟨b,_|⟨d,_|⟨k,_|⟨j,_|⟨t,_|⟨v,l⟩⟩⟩⟩⟩⟩ := x <;> simp at f
  all_goals
    simp [roll] at g
    simp [cells] at m
    simp only [mem_cons,not_mem_nil,or_false] at ex
    rcases ex with rfl|rfl|rfl|rfl|rfl <;> simp +decide [lap,m,good,g]

def stride (b : Bool) (k : Cell) := if b then nextC k else prevC k

structure Raw (A : Type) where
  F : A → A
  G : A → A
  H : A → A
  GF : ∀ x, G (F x) = x
  FG : ∀ x, F (G x) = x
  HH : ∀ x, H (H x) = x
  flag : A → Bool
  cell : A → Cell
  label : A → L
  same : ∀ x, flag (F x) = flag x
  flip : ∀ x, flag (H x) = !flag x
  move : ∀ x, cell (F x) = stride (flag x) (cell x)
  inked : ∀ x, ∃ i, label x = ink i (cell x) ∧ label (F x) = ink i (cell (F x))
  around : ∀ x, lap F x (good (cell x))
  matched : ∀ x, label (H x) = label x
  diff : ∀ x, cell (H x) ≠ cell x
  Z : List (List A)
  full : ∀ x, x ∈ Z.flatten
  nd : Z.flatten.Nodup
  ne : ∀ z ∈ Z, z ≠ []
  vertex : ∀ z ∈ Z, z.map (H ∘ F) = roll z
  gap : 3*(Z.flatten.filter (good ∘ cell)).length < 10*Z.length

theorem inv_full {A : Type} {l : List A} {p : A → A}
    (nd : l.Nodup) (full : ∀ e, e ∈ l) (pp : (l.map p).Perm l) :
    ∃ q : A → A, (∀ e, q (p e) = e) ∧ ∀ e, p (q e) = e := by
  have h : ∀ e, ∃ k, p k = e := fun e => by
    obtain ⟨k,_,eq⟩ := mem_map.mp (pp.symm.subset (full e))
    exact ⟨k,eq⟩
  let q := fun e => Classical.choose (h e)
  have v : ∀ e, p (q e) = e := fun e => Classical.choose_spec (h e)
  refine ⟨q,fun e => ?_,v⟩
  have a := pp.nodup_iff.mpr nd
  exact injective_on a (full _) (full _) (v (p e))

abbrev Edge (l : Row) := {e // e ∈ l}
def onEdge {l : Row} {p : Motion} (pp : (l.map p).Perm l) (e : Edge l) : Edge l :=
  ⟨p e.val,on_set pp e.property⟩

theorem edge_list {l : Row} (h : l.Nodup) (ne : l ≠ []) :
    ∃ J : D → Edge l, (∀ e ∈ l, (J e).val = e) ∧ (l.map J).Nodup ∧
      ∀ e : Edge l, e ∈ l.map J := by
  obtain ⟨e,he⟩ := exists_mem_of_ne_nil l ne
  let J (x : D) : Edge l := if a : x ∈ l then ⟨x,a⟩ else ⟨e,he⟩
  have v : ∀ x ∈ l, (J x).val = x := fun x hx => by simp [J,hx]
  have m : (l.map J).map Subtype.val = l := by
    rw [map_map]
    exact ((map_inj_left (g:=id)).mpr (fun x hx => v _ hx)).trans (map_id _)
  refine ⟨J,v,?_,fun e => mem_map.mpr ⟨e.val,e.property,Subtype.ext (v _ e.property)⟩⟩
  have hd : ((l.map J).map Subtype.val).Nodup := by rw [m]; exact h
  exact hd.of_map _ (fun _ _ n eq => n (congrArg Subtype.val eq))

theorem restrict_perm {l : Row} {p : Motion} (pp : (l.map p).Perm l)
    {J : D → Edge l} (hj : ∀ e ∈ l, (J e).val = e) :
    ((l.map J).map (onEdge pp)).Perm (l.map J) := by
  have eq : (l.map J).map (onEdge pp) = (l.map p).map J := by
    rw [map_map,map_map]
    apply map_inj_left.mpr
    intro x hx
    apply Subtype.ext
    change p (J x).val = (J (p x)).val
    rw [hj _ hx,hj _ (on_set pp hx)]
  rw [eq]
  exact pp.map J

abbrev Dart (A : Type) := Bool × A
def pairList {A} (q : A → A) (e : A) : List (Dart A) :=
  [(true,e),(false,q e)]

theorem interleave {A} (l : List A) (q : A → A) :
    (l.flatMap (pairList q)).Perm (l.map (Prod.mk true) ++ (l.map q).map (Prod.mk false)) := by
  induction l with
  | nil => exact .nil
  | cons e l ih =>
    simp only [flatMap_cons,pairList,cons_append,nil_append,map_cons]
    apply Perm.cons
    exact (ih.cons _).trans perm_middle.symm

theorem vertex_pairs {A} {l : Row} {J : D → A} {q v : A → A}
    {r : Motion} {U : Dart A → Dart A} (rot : l.map r = roll l)
    (fst : ∀ a, U (true,a) = (false,q a))
    (snd : ∀ a, U (false,q a) = (true,v a))
    (eq : ∀ e ∈ l, v (J e) = J (r e)) :
    ((l.map J).flatMap (pairList q)).map U = roll ((l.map J).flatMap (pairList q)) := by
  have data : (l.map J).map v = roll (l.map J) := by
    rw [map_map,roll_map,← rot,map_map]
    exact map_inj_left.mpr eq
  generalize l.map J = t at data ⊢
  cases t with
  | nil => rfl
  | cons a t =>
    suffices ∀ b s, (b::s).map v = s ++ [a] →
        ((b::s).flatMap (pairList q)).map U =
          (false,q b)::(s.flatMap (pairList q)) ++ [(true,a)] from this a t data
    intro b s
    induction s generalizing b with
    | nil =>
      intro h
      simp only [map_cons,nil_append,map_nil,cons.injEq] at h
      simp [pairList,fst,snd,h.1]
    | cons c s ih =>
      intro h
      rw [map_cons,cons_append,cons.injEq] at h
      have m := ih c h.2
      rw [flatMap_cons,map_append,m]
      simp only [pairList,map_cons,map_nil,fst,snd,h.1,cons_append,nil_append,flatMap_cons]

theorem lift_rows {A} (Z : Rows) (J : D → A) (q : A → A) :
    (Z.map (fun z => (z.map J).flatMap (pairList q))).flatten =
      (Z.flatten.map J).flatMap (pairList q) := by
  induction Z <;> simp [*]

theorem sum_count {l : Row} {J : D → Edge l}
    (hj : ∀ e ∈ l, (J e).val = e) (c : D → Cell) (b : Bool)
    (f : Dart (Edge l) → Cell) (a : ∀ e, f (b,e) = c e.val) :
    (((l.map J).map (Prod.mk b)).filter (good ∘ f)).length =
      (l.filter (good ∘ c)).length := by
  rw [filter_map,length_map,filter_map,length_map]
  apply congrArg length
  apply filter_congr
  intro x hx
  simp [Function.comp_def,a,hj _ hx]

theorem has_raw (d : MapPair u P Q n) (nf : Reduced u P Q) (nz : n ≠ 0) :
    ∃ A, Nonempty (Raw A) := by
  have nonempty (r : Row) (h : Face u r) : r ≠ [] := by
    have := h.len
    intro e
    simp [e] at this
  have nz' : Q.flatten ≠ [] := by
    intro bad
    have ep : P.flatten = [] := perm_nil.mp (d.pair.trans (by rw [bad]))
    have p : P = [] := by
      cases P with
      | nil => rfl
      | cons x P => exact (nonempty x (d.pos x (by simp)) (append_eq_nil_iff.mp ep).1).elim
    have q : Q = [] := by
      cases Q with
      | nil => rfl
      | cons x Q => exact (nonempty x (d.neg x (by simp)) (append_eq_nil_iff.mp bad).1).elim
    apply nz
    rw [← d.value,p,q,Int.sub_self]
  obtain ⟨r⟩ := rotations d.pair.symm (d.pair.nodup_iff.mp d.distinct)
  have chi : Q.flatten.length + 2 ≤ Q.length + P.length + r.Z.length := by
    cases P with
    | nil =>
      exact (nz' (perm_nil.mp r.pair)).elim
    | cons x P =>
      have exc : Class12.Exact Q (x :: P) := by
        intro X xp xq
        obtain ⟨V,f,g⟩ := d.plan X xq xp
        exact ⟨V,g,f⟩
      have b := euler r exc (nonempty x (d.pos x (by simp)))
      rw [length_cons]; omega
  obtain ⟨c,pc⟩ := painted d.pos d.distinct
  obtain ⟨w,qc⟩ := painted d.neg r.distinct
  let E := Edge Q.flatten
  obtain ⟨J,hj,nd,full⟩ := edge_list r.distinct nz'
  let p := onEdge r.pp
  let q := onEdge r.pq
  let v := onEdge r.pv
  have pp := restrict_perm r.pp hj
  have pq := restrict_perm r.pq hj
  obtain ⟨pi,ip,pi'⟩ := inv_full nd full pp
  obtain ⟨qi,iq,qi'⟩ := inv_full nd full pq
  let F : Dart E → Dart E := fun (b,e) => (b,if b then q e else pi e)
  let G : Dart E → Dart E := fun (b,e) => (b,if b then qi e else p e)
  let H : Dart E → Dart E := fun (b,e) => (!b,e)
  let S : Dart E → Cell := fun (b,e) => if b then c e.val else w e.val
  let Lb : Dart E → L := fun d => plain u d.2.val
  let seq := fun (z : Row) => (z.map J).flatMap (pairList q)
  let zs := r.Z.map seq
  have counts : zs.flatten.Perm ((Q.flatten.map J).map (Prod.mk true) ++
                                  (Q.flatten.map J).map (Prod.mk false)) := by
    unfold zs seq
    rw [lift_rows]
    exact ((r.vertices.map J).flatMap_right (pairList q)).trans
      ((interleave _ _).trans ((pq.map (Prod.mk false)).append_left _))
  have left (e : E) := follow d.pos pc r.neg (r.pair.subset e.property)
  have right (e : E) := follow d.neg qc r.pos e.property
  change ∀ e, p (pi e) = e at pi'
  have st (e : E) : w (pi e).val = prevC (w e.val) := by
    have h : w (p (pi e)).val = nextC (w (pi e).val) := (right (pi e)).1
    rw [pi'] at h
    rw [h]
    exact (by decide : ∀ i, i = prevC (nextC i)) _
  refine ⟨Dart E,⟨F,G,H,?_,?_,?_,Prod.fst,S,Lb,?_,?_,?_,?_,?_,?_,?_,
    zs,?_,?_,?_,?_,?_⟩⟩
  · rintro ⟨_|_,e⟩ <;> simp [F,G,q,pi',iq]
  · rintro ⟨_|_,e⟩ <;> simp [F,G,p,q,ip,qi']
  · rintro ⟨_|_,e⟩ <;> rfl
  · rintro ⟨_,_⟩; rfl
  · rintro ⟨_,_⟩; rfl
  · rintro ⟨_|_,e⟩
    · exact st e
    · exact (left e).1
  · rintro ⟨_|_,e⟩
    · obtain ⟨i,a,b⟩ := (right (pi e)).2
      change plain u (p (pi e)).val = ink i (w (p (pi e)).val) at b
      rw [pi'] at b
      exact ⟨i,b,a⟩
    · exact (left e).2
  · rintro ⟨_|_,e⟩
    · have a : lap p e (good (w e.val)) := by
        have b := laps d.neg qc r.pos e.property
        cases h : good (w e.val) <;> rw [h] at b <;> exact Subtype.ext b
      have b := lap_inv ip a
      change lap F (false,e) (good (w e.val))
      cases h : good (w e.val) <;> rw [h] at b <;> exact congrArg (Prod.mk false) b
    · have a : lap q e (good (c e.val)) := by
        have b := laps d.pos pc r.neg (r.pair.subset e.property)
        cases h : good (c e.val) <;> rw [h] at b <;> exact Subtype.ext b
      change lap F (true,e) (good (c e.val))
      cases h : good (c e.val) <;> rw [h] at a <;> exact congrArg (Prod.mk true) a
  · rintro ⟨_,_⟩; rfl
  · rintro ⟨_|_,e⟩
    · exact different d nf pc qc (r.pair.subset e.property)
    · exact Ne.symm (different d nf pc qc (r.pair.subset e.property))
  · rintro ⟨_|_,e⟩
    · exact counts.symm.subset (mem_append_right _ (mem_map_of_mem (full e)))
    · exact counts.symm.subset (mem_append_left _ (mem_map_of_mem (full e)))
  · apply counts.nodup_iff.mpr
    have m (b : Bool) : ((Q.flatten.map J).map (Prod.mk b)).Nodup :=
      Pairwise.map _ (fun _ _ h eq => h (congrArg Prod.snd eq)) nd
    refine nodup_append.mpr ⟨m _,m _,?_⟩
    intro x hx y hy
    obtain ⟨a,_,rfl⟩ := mem_map.mp hx
    obtain ⟨b,_,rfl⟩ := mem_map.mp hy
    simp
  · intro z hz
    obtain ⟨l,hl,rfl⟩ := mem_map.mp hz
    obtain ⟨e,t,rfl⟩ := exists_cons_of_ne_nil (r.full l hl)
    simp [seq,pairList]
  · intro z hz
    obtain ⟨l,hl,rfl⟩ := mem_map.mp hz
    refine vertex_pairs (v:=v) (r.vert l hl) (fun _ => rfl) ?_ ?_
    · intro e
      have y : p (v e) = q e := Subtype.ext (r.link _ e.property)
      change (true,pi (q e)) = (true,v e)
      rw [← y,ip]
    · intro e he
      have mem := r.vertices.subset (Class12.row_sub hl he)
      apply Subtype.ext
      change r.v (J e).val = _
      rw [hj _ mem,hj _ (on_set r.pv mem)]
  · have h := (counts.filter (good ∘ S)).length_eq
    rw [filter_append,length_append,sum_count hj c true S (fun _ => rfl),
      sum_count hj w false S (fun _ => rfl)] at h
    rw [h,show zs.length = r.Z.length from length_map seq]
    have m := ordinary_count d.pos pc
    have n' := ordinary_count d.neg qc
    have a := r.pair.length_eq
    have b := (r.pair.filter (good ∘ c)).length_eq
    omega

end Class21
