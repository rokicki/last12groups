import Five.Prune
/-! Compare the area and the secondary score after all cancellations. -/
namespace Crown.Frame
open List Col
open Class12 (D Row Rows Paint par par_perm Integral Exact roll roll_perm
  Motion Rotates Rotations on_set injective_on map_extends nodup_cons_parts
  row_sub allperm par_point par_map par_xor par_agree)
variable {d : Job} {F : Frame d} {u : F.Names} {P Q : Rows} {r s : Row} {n : Int}

variable {A B : Rows} {x y : Row} {f : D → D}

theorem MapPair.flip (M : F.MapPair u P Q n) : F.MapPair u Q P (-n) := by
  refine ⟨M.neg,M.pos,M.pair.symm,M.pair.nodup_iff.mp M.distinct,?_,?_⟩
  · intro X h k
    obtain ⟨V,a,b⟩ := M.plan X k h
    exact ⟨V,b,a⟩
  · have z := M.value
    omega

theorem price_flip (u : F.Names) (P Q : Rows) : price u Q P = price u P Q := by
  simp only [price,weight2,Nat.add_comm]

theorem Minimal.flip (M : Minimal u P Q n) : Minimal u Q P (-n) := by
  refine ⟨M.toMapPair.flip,by have := M.nonzero; omega,?_⟩
  rw [price_flip]
  exact M.small

theorem weight_add (u : F.Names) (P Q : Rows) (c : Ink → Nat) :
    weight u c (P++Q) = weight u c P + weight u c Q := by simp [weight]

namespace Duo
variable {p q : Duo} {L : List Duo}

theorem apply_join (M : F.MapPair u P Q n) (N : F.MapPair u A B 0)
    (apart : (P.flatten ++ A.flatten).Nodup)
    (hp : p.top ∈ P) (hn : p.bot ∈ B)
    (a : Agrees u (P++A) (Q++B) (p::L))
    (k : Linked u (fun q => cross u q p) L) :
    Smaller u n (P++A) (Q++B) (p::L) := by
  obtain ⟨R,r⟩ := pluck hp
  obtain ⟨S,s⟩ := pluck hn
  have rr := r.append (.refl A)
  have ss := (Perm.refl Q).append s
  obtain ⟨U,V,w,e⟩ := join (M.reorder r (.refl _)) (N.reorder (.refl _) s)
    ((r.flatten.append (.refl _)).nodup_iff.mp apart) (a.reorder rr ss) k
  refine ⟨U,V,w,fun c => ?_⟩
  rw [← e c,weight2,weight_perm rr,weight_perm ss];rfl

def big (s : List Ink) : Prop :=
  22 < s.length ∨ (s.length = 22 ∧ 15 < (s.map (fun t => (cost .C5 t).2)).sum)

instance (s : List Ink) : Decidable (big s) := by unfold big;infer_instance

theorem limit {F : Frame .C5} {u : F.Names}
    (M : Minimal u P Q n) (N : F.MapPair u A B 0)
    (apart : (P.flatten ++ A.flatten).Nodup)
    (priceN : price u A B = (44,30))
    (hp : p.top ∈ P) (hn : p.bot ∈ B)
    (a : Agrees u (P++A) (Q++B) (p::L))
    (k : Linked u (fun q => cross u q p) L) :
    ¬ big (((p::L).map (sig u)).map F.label) := by
  obtain ⟨U,V,w,e⟩ := apply_join M.toMapPair N apart hp hn a k
  have le := M.small w M.nonzero
  have b := e (fun s => (cost .C5 s).1)
  have c := e (fun s => (cost .C5 s).2)
  have f (t : Ink) : (cost .C5 t).1 = 1 := by cases t <;> rfl
  have g (l : List (List F.Edge)) :
      (l.map (fun s => (cost .C5 (F.label s)).1)).sum = l.length := by
    induction l with
    | nil => rfl
    | cons t l h => rw [map_cons,sum_cons,f,h,length_cons,Nat.add_comm]
  simp only [price,weight2,leCost,weight_add,Prod.mk.injEq,earn,g] at le b c priceN
  unfold big
  rw [length_map,map_map,Function.comp_def]
  omega
end Duo

end Crown.Frame
