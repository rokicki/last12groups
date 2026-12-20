import Crown.Glue
/-! The unsigned edges of a fresh seam really are new. -/
namespace Crown.Frame
open List Col
open Class12 (D Row Rows Paint par par_perm Integral Exact roll roll_perm
  Motion Rotates Rotations on_set injective_on map_extends nodup_cons_parts
  row_sub allperm par_point par_map par_xor par_agree)
variable {d : Job} {F : Frame d} {u : F.Names} {P Q : Rows} {r s : Row} {n : Int}

namespace Loop
variable {α : Type} {a b c : Ray} {L M N : Loop} {K J : Loops}
variable {X V : Paint} {f : Ray -> α} {v w : α}

structure Solid (L : Loop) : Prop where
  nd : L.Nodup
  rev : ∀ a ∈ L, a.rev ∈ L

structure Complete (K : Loops) : Prop where
  solid : Solid K.flatten
  plan : Plan K

theorem Solid.reorder (s : Solid L) (p : L.Perm M) : Solid M :=
  ⟨p.nodup_iff.mp s.nd,fun _ h => p.subset (s.rev _ (p.symm.subset h))⟩

theorem Complete.reorder (s : Complete K) (p : K.Perm J) : Complete J :=
  ⟨s.solid.reorder p.flatten,plan_perm p s.plan⟩

theorem Complete.turn (s : Complete ((L++M)::K)) : Complete ((M++L)::K) :=
  ⟨s.solid.reorder (perm_append_comm.append_right _),plan_turn s.plan⟩

theorem back_perm (M : Loop) : (back M).Perm (M.map Ray.rev) :=
  (reverse_perm M).map _

theorem fst_eq {a b : Ray} (h : a.1 = b.1) : a=b ∨ a.rev=b := by
  obtain ⟨i,_|_⟩ := a <;> obtain ⟨j,_|_⟩ := b <;>
    change i=j at h <;> subst j <;> simp [Ray.rev]

theorem fresh_iff : Fresh M K ↔ (edges M).Nodup ∧
    ∀ a ∈ M, a ∉ K.flatten ∧ a.rev ∉ K.flatten := by
  unfold Fresh
  apply and_congr_right
  intro _
  constructor
  · intro h a m
    have f := h a.1 (mem_map_of_mem m)
    constructor
    · intro p
      obtain ⟨r,k,v⟩ := mem_flatten.mp p
      exact f _ k (mem_map_of_mem v)
    · intro p
      obtain ⟨r,k,v⟩ := mem_flatten.mp p
      exact f _ k (mem_map.mpr ⟨_,v,rfl⟩)
  · intro h j p r k u
    obtain ⟨a,m,rfl⟩ := mem_map.mp p
    obtain ⟨b,l,e⟩ := mem_map.mp u
    have z := mem_flatten.mpr (show ∃ t ∈ K, b ∈ t from ⟨r,k,l⟩)
    rcases fst_eq e.symm with rfl|rfl
    · exact (h _ m).1 z
    · exact (h _ m).2 z

theorem both_nd : (M ++ back M).Nodup ↔ (edges M).Nodup := by
  induction M with
  | nil => simp
  | cons a M ih =>
    have p : ((a::M) ++ back (a::M)).Perm (a::a.rev::(M++back M)) := by
      rw [cons_append,back_cons,<-append_assoc]
      exact .cons _ (by simpa using (perm_middle (a:=a.rev) (l₁:=M++back M) (l₂:=[])))
    rw [p.nodup_iff,nodup_cons,nodup_cons,ih,edges_cons,nodup_cons]
    have e : a.1 ∈ edges M ↔ a ∈ M ∨ a.rev ∈ M := by
      constructor
      · intro z
        obtain ⟨b,m,l⟩ := mem_map.mp z
        rcases fst_eq l.symm with rfl|rfl
        · exact Or.inl m
        · exact Or.inr m
      · rintro (h|h) <;> exact mem_map.mpr ⟨_,h,rfl⟩
    have y : a ≠ a.rev := by
      intro h
      have w := congrArg Prod.snd h
      simp at w
    simp only [e,mem_cons,mem_append,in_back,Ray.rev_rev,y,false_or]
    grind

theorem both (M : Loop) (K : Loops) :
    Solid ((M ++ back M) ++ K.flatten) ↔ Solid K.flatten ∧ Fresh M K := by
  have h (a : Ray) : a ∈ M ++ back M ↔ a.rev ∈ M ++ back M := by simp [or_comm]
  rw [fresh_iff]
  constructor
  · intro e
    obtain ⟨u,v,g⟩ := nodup_append.mp e.nd
    have y : ∀ a ∈ M ++ back M, a ∉ K.flatten := fun a m k => g a m a k rfl
    refine ⟨⟨v,fun a m => ?_⟩,both_nd.mp u,fun a m => ?_⟩
    · exact (mem_append.mp (e.rev _ (mem_append_right _ m))).resolve_left
        (fun k => y _ ((h _).mpr k) m)
    · have z : a ∈ M ++ back M := mem_append_left _ m
      exact ⟨y a z,y _ ((h _).mp z)⟩
  · rintro ⟨s,t,q⟩
    refine ⟨nodup_append.mpr ⟨both_nd.mpr t,s.nd,?_⟩,?_⟩
    · rintro a m _ g rfl
      rcases mem_append.mp m with k|k
      · exact (q a k).1 g
      · exact (q _ (in_back.mp k)).2 (by rw [Ray.rev_rev];exact g)
    · intro a m
      exact mem_append.mpr ((mem_append.mp m).imp (h _).mp (s.rev a))

end Loop
end Crown.Frame
