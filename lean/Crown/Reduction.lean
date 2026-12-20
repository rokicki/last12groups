import Crown.Maps

/-! Reduction to the absence of a charged common expansion. -/
namespace Crown.Census
open Job Class2

theorem distinct2882 {F : Frame C1} (ok : F.Consistent) : Distinct row2882 .b :=
  by_model _ _ (map1 F) .b (F.orbit ok 1 (.inl rfl))

theorem distinct2895 {F : Frame C5} (ok : F.Consistent) : Distinct row2895 .b :=
  by_model _ _ (map5 F.shift_cube (law5 F)) .b (F.orbit ok (-1) (.inr rfl))

theorem distinct27490 {F : Frame C5} (ok : F.Consistent) : Distinct row27490 .c := by
  refine by_model _ _ (map27490 F.shift_cube (law5 F)) .c ?_
  change forall m n : Nat, (~(F.along (-1)))^m = (~(F.along (-1)))^n -> m = n
  rw [F.al_inv]
  exact F.orbit ok 1 (.inl rfl)

theorem distinct34884 {F : Frame C5} (ok : F.Consistent) : Distinct row34884 .b :=
  by_model _ _ (map34884 F.shift_cube (law5 F)) .b (F.orbit ok (-1) (.inr rfl))

theorem distinct34888 {F : Frame C5} (ok : F.Consistent) : Distinct row34888 .b := by
  refine by_model _ _ (map34888 F.shift_cube (law5 F)) .b ?_
  change forall m n : Nat, (~(F.along (-1)))^m = (~(F.along (-1)))^n -> m = n
  rw [F.al_inv]
  exact F.orbit ok 1 (.inl rfl)

theorem class1 {F : Frame C1} (ok : F.Consistent) : Infinite row2882 :=
  infinite _ (distinct2882 ok)

theorem class5 {F : Frame C5} (ok : F.Consistent) :
    Infinite row2895 /\ Infinite row27490 /\ Infinite row34884 /\ Infinite row34888 :=
  ⟨infinite _ (distinct2895 ok),infinite _ (distinct27490 ok),
    infinite _ (distinct34884 ok),infinite _ (distinct34888 ok)⟩

end Crown.Census
