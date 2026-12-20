import Crown.Around
/-! The four-corner calculation in both tables. -/

namespace Crown
open Col

def mate : Col -> Ink -> Ink
  | x,.o | z,.j | y,.k => .i
  | y,.o | x,.k | z,.i => .j
  | z,.o | y,.i | x,.j => .k
  | x,.i | y,.j | z,.k => .o

@[simp] theorem mate_mate (c : Col) (s : Ink) : mate c (mate c s) = s := by
  cases c <;> cases s <;> rfl

theorem mate_diff (c : Col) (s : Ink) : mate c s ≠ s := by
  cases c <;> cases s <;> decide

theorem mate_inj {c : Col} {s t : Ink} (h : mate c s = mate c t) : s=t := by
  simpa using congrArg (mate c) h

theorem mate_comm (c u : Col) (s : Ink) : mate c (mate u s) = mate u (mate c s) := by
  cases c <;> cases u <;> cases s <;> rfl

theorem mate_sum (d : Job) (c : Col) (s : Ink) :
    entry d s c + entry d (mate c s) c = first d := by
  cases d <;> cases c <;> cases s <;> rfl

theorem other_mates {s t : Ink} {c u : Col}
    (h : s ≠ t) (k : mate c s ≠ t) (l : c ≠ u) :
    t = mate u s ∨ t = mate u (mate c s) := by
  revert h k l
  cases s <;> cases t <;> cases c <;> cases u <;> decide

theorem fourth (d : Job) (c : Col) (s t u v : Ink) (a : s ≠ t) (b : t ≠ u)
    (p : u ≠ v) (q : v ≠ s)
    (h : entry d s c + entry d u c = entry d t c + entry d v c) :
    u = mate c s := by
  revert a b p q h
  cases d <;> cases c <;> cases s <;> cases t <;> cases u <;> cases v <;> decide
end Crown

namespace Crown.Frame
open List Col
open Class12 (D Row Rows Paint par par_perm Integral Exact roll roll_perm
  Motion Rotates Rotations on_set injective_on map_extends nodup_cons_parts
  row_sub allperm par_point par_map par_xor par_agree)
variable {d : Job} {F : Frame d} {u : F.Names} {P Q : Rows} {r s : Row} {n : Int}

namespace Net
variable {T : Net F} {i j : D}
variable {a b c : Ray}

theorem opposite (ha : T.ok a) (v : T.val a = 4) :
    T.ink (T.spin (T.spin a)) = mate (T.base a) (T.ink a) := by
  have t := ha.read.2
  rw [v] at t
  change T.spin (T.spin (T.spin (T.spin a))) = a at t
  have b := diff_next ha.spin.spin.spin
  rw [t] at b
  apply fourth d _ _ _ _ _ (diff_next ha) (diff_next ha.spin) (diff_next ha.spin.spin) b
  have z := ha.balance (by rw [v]; split <;> decide)
  rw [ring,v] at z
  simp only [walk,map_cons,map_nil,sum_cons,sum_nil,Int.add_zero,jumpR,
    spin_base ha,spin_base ha.spin,spin_base ha.spin.spin,spin_snd,Bool.not_not] at z
  cases e : a.2 <;> simp [e] at z <;> omega

theorem across_ink (ha : T.ok a) :
    T.ink (T.spin a).rev = T.ink a := side_ink ha

theorem back_pair (ha : T.ok a) (v : T.val a = 4) :
    T.ink (T.spin a) = mate (T.base a) (T.ink a.rev) := by
  obtain ⟨c,g,rfl⟩ := ha.before
  rw [spin_val g] at v
  rw [across_ink g,spin_base g,opposite g v]

theorem gap (ha : T.ok a) (v : T.val a = 4) :
    T.ink a.rev = mate (T.base a.rev) (T.ink a) ∨
    T.ink a.rev = mate (T.base a.rev) (mate (T.base a) (T.ink a)) := by
  apply other_mates (diff_rev ha) _ (T.base_ne a)
  intro h
  have k := back_pair ha v
  rw [<-h,mate_mate] at k
  exact diff_next ha k.symm

end Net
end Crown.Frame
