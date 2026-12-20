import Five.Duo
/-! Accounting for cancellation of an entire matching tree. -/
namespace Crown.Frame
open List Col
open Class12 (D Row Rows Paint par par_perm Integral Exact roll roll_perm
  Motion Rotates Rotations on_set injective_on map_extends nodup_cons_parts
  row_sub allperm par_point par_map par_xor par_agree)
variable {d : Job} {F : Frame d} {u : F.Names} {P Q : Rows} {r s : Row} {n : Int}

variable {A B : Rows} {x y : Row} {f : D → D}

namespace Duo
variable {p q t : Duo} {L : List Duo}

noncomputable def earn (u : F.Names) (c : Ink → Nat) (L : List Duo) :=
  ((L.map (sig u)).map (fun s => c (F.label s))).sum

def Smaller (u : F.Names) (n : Int) (P Q : Rows) (L : List Duo) : Prop :=
  ∃ A B, F.MapPair u A B n ∧ ∀ c, weight2 u c P Q = weight2 u c A B + 2 * earn u c L

theorem cut (hp : ∀ r ∈ p.top::P, F.Face u r) (hq : ∀ r ∈ p.bot::Q, F.Face u r)
    (pair : (p.top::P : Rows).flatten.Perm (p.bot::Q : Rows).flatten)
    (nd : (p.top::P : Rows).flatten.Nodup)
    (value : F.bill u (p.top::P) - F.bill u (p.bot::Q) = n)
    (a : Agrees u (p.top::P) (p.bot::Q) (p::L))
    (k : Linked u (fun q => ready q ∨ cross u q p) L)
    (plan : ∀ f, Switch u p.top p.bot f → Exact P (Q.map (map f)))
    (ih : ∀ Q' L', L'.length = L.length → F.MapPair u P Q' n →
      Agrees u P Q' L' → Linked u ready L' → Smaller u n P Q' L') :
    Smaller u n (p.top::P) (p.bot::Q) (p::L) := by
  have sq := hp _ mem_cons_self
  have nd' := pair.nodup_iff.mp nd
  have eq : p.top.map u = p.bot.map u := (a.good _ mem_cons_self).2.2
  obtain ⟨f,s⟩ := switch_exists eq sq (nodup_cons_parts nd).1 (nodup_cons_parts nd').1
  obtain ⟨h,j⟩ := sew_list a k sq s nd nd'
  have m : F.MapPair u P (Q.map (map f)) n := by
    refine ⟨(forall_mem_cons.mp hp).2,?_,?_,(nodup_cons_parts nd).2.1,plan _ s,?_⟩
    · intro r hr
      obtain ⟨b,hb,rfl⟩ := mem_map.mp hr
      unfold Face
      rw [s.labels]
      exact hq b (mem_cons_of_mem _ hb)
    · have v := s.restrict (l := P.flatten) (r := Q.flatten) pair nd
      rwa [map_flatten] at v
    · change entry d (F.label (p.top.map u)) Col.x + F.bill u P -
        (entry d (F.label (p.bot.map u)) Col.x + F.bill u Q) = n at value
      have v : F.bill u (Q.map (map f)) = F.bill u Q := by
        simp only [bill,map_map,Function.comp_def,s.labels]
      rw [eq] at value
      rw [v]
      omega
  obtain ⟨A,B,w,e⟩ := ih _ _ (length_map _) m h j
  refine ⟨A,B,w,fun c => ?_⟩
  have r := e c
  have v : weight u c (Q.map (map f)) = weight u c Q := by
    simp only [weight,map_map,Function.comp_def,s.labels]
  simp only [weight2,v,earn,sew_sig] at r
  have wcons (i : Row) (z : Rows) :
      weight u c (i::z) = c (F.label (i.map u)) + weight u c z := rfl
  simp only [weight2,wcons,earn,map_cons,sum_cons,show sig u p = p.bot.map u from eq,eq]
  omega

theorem prune (M : F.MapPair u P Q n) (a : Agrees u P Q L) (k : Linked u ready L) :
    Smaller u n P Q L := by
  generalize le : L.length = l
  induction l generalizing L P Q with
  | zero =>
    rw [length_eq_zero_iff.mp le]
    exact ⟨P,Q,M,fun c => by simp [earn]⟩
  | succ l ih =>
    obtain _|⟨p,L⟩ := L
    · simp at le
    rw [length_cons,Nat.succ.injEq] at le
    obtain ⟨cp,cq,_⟩ := a.good p mem_cons_self
    obtain ⟨R,r⟩ := pluck cp
    obtain ⟨S,s⟩ := pluck cq
    have m := M.reorder r s
    rw [Linked] at k
    obtain ⟨i,hi,ki⟩ := k.1
    have h := cut m.pos m.neg m.pair m.distinct m.value (a.reorder r s) k.2
      (fun _ f => f.cancel (m.pos _ mem_cons_self) m.distinct (m.pair.nodup_iff.mp m.distinct)
        m.plan hi ki)
      (fun _ _ len g b w => ih g b w (len.trans le))
    obtain ⟨U,V,y,e⟩ := h
    refine ⟨U,V,y,fun c => ?_⟩
    rw [← e c,weight2,weight_perm r,weight_perm s];rfl

theorem join (M : F.MapPair u (p.top::P) Q n) (N : F.MapPair u A (p.bot::B) 0)
    (apart : ((p.top::P : Rows).flatten ++ A.flatten).Nodup)
    (a : Agrees u ((p.top::P)++A) (Q++(p.bot::B)) (p::L))
    (k : Linked u (fun q => cross u q p) L) :
    Smaller u n ((p.top::P)++A) (Q++(p.bot::B)) (p::L) := by
  have s : (Q++(p.bot::B)).Perm (p.bot::(Q++B)) := perm_middle
  have pos := forall_mem_append.mpr ⟨M.pos,N.pos⟩
  have neg := (allperm s).mp (forall_mem_append.mpr ⟨M.neg,N.neg⟩)
  have pair : ((p.top::P)++A).flatten.Perm (p.bot::(Q++B) : Rows).flatten := by
    apply Perm.trans _ s.flatten
    rw [flatten_append,flatten_append]
    exact M.pair.append N.pair
  have value : F.bill u ((p.top::P)++A) - F.bill u (p.bot::(Q++B)) = n := by
    rw [← bill_perm s]
    have add (R S : Rows) : F.bill u (R++S) = F.bill u R + F.bill u S := by
      simp only [bill,map_append,sum_append]
    rw [add,add]
    have e := M.value
    have g := N.value
    omega
  have b : Linked u (fun q => ready q ∨ cross u q p) L := by
    simpa only [map_id] using Linked.transform (g:=id)
      (H:=fun q => ready q ∨ cross u q p) k (fun _ _ h => Or.inr h)
      (fun _ _ _ _ h => h)
  have z := cut (P:=P++A) (Q:=Q++B) pos neg pair
    (show ((p.top::P)++A).flatten.Nodup by rwa [flatten_append])
    value (a.reorder (.refl _) s) b (fun _ t => t.splice M N apart)
    (fun _ _ _ => prune)
  obtain ⟨U,V,h,e⟩ := z
  refine ⟨U,V,h,fun c => ?_⟩
  rw [← e c,weight2,weight_perm s]; rfl

end Duo
end Crown.Frame
