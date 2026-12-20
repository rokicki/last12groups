import Crown.HighGate

namespace Crown.Frame
open List Col
open Class12 (D Row Rows Paint par par_perm Integral Exact roll roll_perm
  Motion Rotates Rotations on_set injective_on map_extends nodup_cons_parts
  row_sub allperm par_point par_map par_xor par_agree)
variable {F : Frame .C1} {u : F.Names} {P Q : Rows} {r s : Row} {n : Int}

namespace Net
variable {T : Net F} {i j : D}
variable {a b c : Ray}

noncomputable section
open Classical

open Crown.Frame.One


variable {L : Bans}
theorem high_flat (ha : T.ok a) (v : 12≤T.val a) (k : T.plain a) (L : Bans) :
    singlesAt (T.gate L a) (T.gate L (T.spin a)) ⊆ highList := by
  have r : T.free (T.spin a) := ⟨by rw [spin_val ha];exact k.1.1,k.2⟩
  have x := (palettes ha k.1).1
  have y := (palettes ha.spin r).2
  rw [offer_across ha,spin_base ha,spin_snd,offer_plain k] at y
  rw [offer_plain k] at x
  have b : (T.val a.rev==4)=false := by simp [k.1.2]
  have c : (T.val (T.spin a).rev==4)=false := by simp [r.2]
  rw [gate_high ha v,gate_high ha.spin (by rw [spin_val ha];exact v),b,c,
    offer_across ha,spin_snd,spin_base ha,offer_plain k]
  exact fun _ g => over_cases (in_colors (T.base a)) (over_cases (in_signs a.2)
    (mem_append_left _ (mem_append_left _ (over_cases (in_inks (T.ink a))
      (over_cases x (over_cases y g))))))

theorem high_pair (ha : T.ok a) (v : 12≤T.val a) (k : T.free a)
    (w : T.val (T.spin a).rev=4) (L : Bans) :
    doublesAt (T.gate L a) (T.gate L (T.spin a)) (T.gate L (T.spin (T.spin a))) ⊆ highList := by
  have r := nonfour_next ha.spin w
  have x := (palettes ha k).1
  have y := (palettes ha.spin.spin r).2
  obtain ⟨j,h⟩ := long_pair_data ha w
  rw [offer_across ha.spin,h,spin_base ha.spin,spin_base ha,spin_snd,spin_snd,Bool.not_not] at y
  have b : (T.val a.rev==4)=false := by simp [k.2]
  have c : (T.val (T.spin (T.spin a)).rev==4)=false := by simp [r.2]
  have s : 12≤T.val (T.spin a) := by rw [spin_val ha];exact v
  simp only [gate_high ha v,gate_high ha.spin s,
    gate_high ha.spin.spin (by rw [spin_val ha.spin];exact s),offer_across ha.spin,
    offer_across ha,b,c,w,beq_self_eq_true,spin_snd,Bool.not_not,spin_base ha.spin,spin_base ha,h]
  exact fun _ g => over_cases (in_colors (T.base a)) (over_cases (in_signs a.2)
    (mem_append_left _ (mem_append_right _ (over_cases j (over_cases x (over_cases y g))))))

theorem high_triple (ha : T.ok a) (v : 12≤T.val a) (k : T.free a)
    (w : T.shape a) (L : Bans) :
    triplesAt (T.gate L a) (T.gate L (T.spin a)) (T.gate L (T.spin (T.spin a)))
      (T.gate L (T.spin (T.spin (T.spin a)))) ⊆ highList := by
  simp only [shape,Bool.and_eq_true,bne_iff_ne,beq_iff_eq (α:=Tone)] at w
  obtain ⟨⟨⟨⟨⟨_,q⟩,p⟩,j⟩,h⟩,i⟩ := w
  have s : 12≤T.val (T.spin a) := by rw [spin_val ha];exact v
  have u : 12≤T.val (T.spin (T.spin a)) := by rw [spin_val ha.spin];exact s
  have z : 12≤T.val (T.spin (T.spin (T.spin a))) := by rw [spin_val ha.spin.spin];exact u
  have r : T.free (T.spin (T.spin (T.spin a))) := ⟨by omega,q⟩
  have x := (palettes ha k).1
  have y := (palettes ha.spin.spin.spin r).2
  have m := Bool.eq_not_of_ne p.symm
  rw [m] at i
  rw [j] at x
  simp only [offer_across ha.spin.spin,i,spin_base ha.spin.spin,spin_base ha.spin,
    spin_base ha,spin_snd,Bool.not_not] at y
  have b : (T.val a.rev==4)=false := by simp [k.2]
  have c : (T.val (T.spin (T.spin (T.spin a))).rev==4)=false := by simp [q]
  simp only [gate_high ha v,gate_high ha.spin s,gate_high ha.spin.spin u,
    gate_high ha.spin.spin.spin z,offer_across ha.spin.spin,offer_across ha.spin,
    offer_across ha,b,c,m,spin_snd,Bool.not_not,spin_base ha.spin.spin,spin_base ha.spin,
    spin_base ha,j,h,i]
  exact fun _ g => over_cases (in_colors (T.base a)) (over_cases (in_signs a.2)
    (mem_append_right _ (over_cases (in_signs (T.val (T.spin a).rev==4))
      (over_cases x (over_cases y g)))))
end


end Net
end Crown.Frame
namespace Crown.Frame
open List Col
open Class12 (D Row Rows Paint par par_perm Integral Exact roll roll_perm
  Motion Rotates Rotations on_set injective_on map_extends nodup_cons_parts
  row_sub allperm par_point par_map par_xor par_agree)
variable {F : Frame .C1} {u : F.Names} {P Q : Rows} {r s : Row} {n : Int}

namespace Net
variable {T : Net F} {i j : D}
variable {a b c : Ray}

noncomputable section
open Classical

open Crown.Frame.One


variable {B : Book} {L : Bans} {l : List Arc}

theorem through_high (ha : T.ok a) (v : 12≤T.val a) (k : T.free a) (L : Bans) :
    T.listAt L a ⊆ highList := by
  rw [listAt,stages,ite_eq_right (mt (mark_gate ha L).mp k.2)]
  intro z u
  rcases mem_append.mp u with w|w
  · split at w
    next h => exact high_pair ha v k ((mark_gate ha.spin L).mp h) L w
    next h => exact high_flat ha v ⟨k,mt (mark_gate ha.spin L).mpr h⟩ L w
  · split at w
    next h =>
      simp only [Gate.rim,gate_s ha,gate_s ha.spin,gate_s ha.spin.spin,gate_s ha.spin.spin.spin] at h
      exact high_triple ha v k h L w
    · contradiction

theorem high_covered (ha : T.ok a) (v : 12≤T.val a) (k : T.free a)
    (t : highPrices B) (L : Bans) : covered B (T.listAt L a) := by
  apply all_eq_true.mpr
  intro e h
  exact (Bool.and_eq_true_iff.mp (all_eq_true.mp t _ (through_high ha v k L h))).1

theorem Journey.high (g : T.Journey L B a l) (ha : T.ok a)
    (v : 12≤T.val a) (p : T.startAt B a) : l ⊆ highList := by
  induction l generalizing a with
  | nil => exact nil_subset _
  | cons e l ih =>
    rw [Journey] at g
    rw [cons_subset]
    exact ⟨through_high ha v p.1 L g.1.mem,ih g.2 (ha.adv e.len)
      (by rw [val,ha.loc];exact v) g.1.ends⟩

theorem all_paid (t : T.Best) (f : T.Avoids L) (s : allSmall B L)
    (u : highPrices B) : T.Funded B := by
  apply paid t f
  intro a ha k
  by_cases v : T.val a ≤ 10
  · exact (small_tests ha k v s).1
  have y : T.val a = 2*(T.home a).length := rfl
  exact high_covered ha (by omega) k u L
end


end Net
end Crown.Frame
