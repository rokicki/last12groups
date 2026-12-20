import Crown.Fall

/-! A construction works for any exterior, including folded rims.
Its value specifies the added labels and vertex visits. -/
namespace Crown.Frame
open List Col
open Class12 (D Row Rows Paint par par_perm Integral Exact roll roll_perm
  Motion Rotates Rotations on_set injective_on map_extends nodup_cons_parts
  row_sub allperm par_point par_map par_xor par_agree)
variable {d : Job} {F : Frame d} {u : F.Names} {P Q : Rows} {r s : Row} {n : Int}

open Tile Loop
variable {S U : Site F} {a b c e : Ray} {L M N : Loop} {K : Loops}
variable {R W : List Port} {A B C : Port} {t : Tile} {J : List Tile} {m : Int}

variable {h : Bool} {l : Ink} {f : Account}

def Result (S : Site F) (J : List Tile) (f : Account) (P : Rows) :=
  ∃ U : Site F, ∃ I : List Tile, Valid U I ∧ Complete (loops I) ∧
    (∀ k, ledger I k = f k + ledger J k) ∧ (foot U I).Perm (P ++ foot S J)

def Build (d : Job) (R : List Port) (f : Account) (P : Rows) : Prop :=
  ∀ ⦃F : Frame d⦄ (S : Site F) (J : List Tile) (L : Loop),
    Valid S J -> Complete (L::loops J) -> S.Rim R L -> Result S J f P

def enter (h : Bool) (l : Ink) (f : Account) : Account := fun k => k h l + f k

theorem Result.extend (r : Result U (t::J) f P)
    (g : S.Keep U (loops J).flatten) (x : t.pos = h) (y : t.ink = l)
    (z : t.loop.map U.tag = Q) : Result S J (enter h l f) (Q++P) := by
  obtain ⟨V,I,m,n,v,c⟩ := r
  refine ⟨V,I,m,n,fun k => ?_,?_⟩
  · rw [v,ledger_cons,costOf,x,y,enter]
    omega
  · rw [foot_cons,z,<-g.foot,<-append_assoc] at c
    exact c.trans (perm_append_comm.append_right _)

theorem Build.seed (ang : Angle h A B C) (u : A.power = toll d h l A)
    (v : B.power = toll d h l B) (w : C.power = toll d h l C) :
    Build d [A,B,C] (fun k => k h l) [A.tag,B.tag,C.tag] := by
  intro F S J L x y z
  have g := z.length
  obtain _|⟨a,_|⟨b,_|⟨c,t⟩⟩⟩ := L <;> simp at g
  subst t
  simp only [Site.rim_cons,Site.span_cons,Site.span_nil] at z
  obtain ⟨f,i,p,j,q,m⟩ := z
  rw [v] at p
  rw [w] at q
  rw [u] at m
  obtain ⟨t,r⟩ := Site.triangle ang f i j m p q
  refine ⟨S,Tile.mk a b c l::J,forall_mem_cons.mpr ⟨t,x⟩,y,?_,?_⟩
  · intro k
    rw [ledger_cons,costOf,pos]
    simp only [r]
  · rw [foot_cons]
    simp only [loop,map_cons,map_nil,f.2,i.2,j.2]
    exact Perm.refl _

theorem split_lists {α β : Type} {A B : List α} {C : List β}
    (h : (A++B).length = C.length) : ∃ X Y, C=X++Y ∧ A.length = X.length ∧
      B.length = Y.length := by
  rw [length_append] at h
  exact ⟨_,_,(take_append_drop A.length C).symm,by rw [length_take];omega,
    by rw [length_drop];omega⟩

theorem Build.turn (p : Build d (R++W) f P) : Build d (W++R) f P := by
  intro F S J L u v w
  obtain ⟨X,Y,rfl,h,_⟩ := split_lists w.length
  exact p S J _ u v.turn (w.turn h)

theorem Build.rise (p : Build d (A::C::R) f P)
    (ang : Angle h A B C) (v : B.power = toll d h l B) :
    Build d (plus d h l A::B::plus d h l C::R) (enter h l f)
      ([A.tag,B.tag,C.tag]++P) := by
  intro F S J L x y z
  have g := z.length
  obtain _|⟨a,_|⟨b,_|⟨c,L⟩⟩⟩ := L <;> try simp at g
  obtain ⟨i,k⟩ := spare_one ((a::b::c::L)::loops J) (!h)
  obtain ⟨U,m,w,u,t,r⟩ := Site.ear ang v z rfl k
  have o := (Site.keep_app.mp m).2
  let cell := Tile.mk a b (Ray.rev (i,!h)) l
  have q : Complete (cell.loop::((i,!h)::c::L)::loops J) :=
    Complete.split (L:=[a,b]) (N:=c::L) y k
  have s := p U (cell::J) _ (forall_mem_cons.mpr ⟨u,o.valid x⟩)
    (q.reorder (Perm.swap _ _ _)) w
  exact s.extend o t rfl r

theorem Build.fall (p : Build d (A::C::B::R) f P)
    (ang : Angle h A B C) (v : C.power = -toll d h l C) :
    Build d (plus d h l A::plus d h l B::R) (enter h l f)
      ([A.tag,B.tag,C.tag]++P) := by
  intro F S J L x y z
  have g := z.length
  obtain _|⟨a,_|⟨b,L⟩⟩ := L <;> try simp at g
  obtain ⟨i,j,k⟩ := spare ((a::b::L)::loops J) (!h) (!h)
  obtain ⟨U,m,w,u,t,r⟩ := Site.pair ang v z rfl rfl k
  have o := (Site.keep_app.mp m).2
  let cell := Tile.mk a (Ray.rev (j,!h)) (Ray.rev (i,!h)) l
  have q : Complete (cell.loop::((i,!h)::(j,!h)::b::L)::loops J) :=
    Complete.split (L:=[a]) (N:=b::L) y k
  have s := p U (cell::J) _ (forall_mem_cons.mpr ⟨u,o.valid x⟩)
    (q.reorder (Perm.swap _ _ _)) w
  exact s.extend o t rfl r
end Crown.Frame
