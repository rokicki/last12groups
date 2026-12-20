import Crown.Reduction
import Crown.Frames

/-! The two remaining geometric statements and their exact consequences. -/
namespace Crown
open Census
variable {d : Job}

def NoCharge (F : Frame d) :=
  forall u P Q n, F.MapPair u P Q n -> n = 0

theorem consistent {F : Frame d} (h : F.Separated) (k : NoCharge F) :
    F.Consistent := by
  intro n a
  obtain ⟨u,P,Q,m⟩ := Frame.from_join h a
  exact k u P Q _ m

theorem from_one (h : NoCharge one) : Infinite row2882 :=
  class1 (consistent one_sep h)

theorem from_five (h : NoCharge five) :
    Infinite row2895 /\ Infinite row27490 /\ Infinite row34884 /\ Infinite row34888 :=
  class5 (consistent five_sep h)

theorem generators_one (h : NoCharge one) : Distinct row2882 .b :=
  distinct2882 (consistent one_sep h)

theorem generators_five (h : NoCharge five) :
    Distinct row2895 .b /\ Distinct row27490 .c /\ Distinct row34884 .b /\
    Distinct row34888 .b := by
  have q := consistent five_sep h
  exact ⟨distinct2895 q, distinct27490 q, distinct34884 q, distinct34888 q⟩

end Crown
