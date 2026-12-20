import Crown.Touch
/-! A four seen by both ends of an edge lies on an incident triangle. -/
namespace Crown.Frame
open List Col
open Class12 (D Row Rows Paint par par_perm Integral Exact roll roll_perm
  Motion Rotates Rotations on_set injective_on map_extends nodup_cons_parts
  row_sub allperm par_point par_map par_xor par_agree)
variable {d : Job} {F : Frame d} {u : F.Names} {P Q : Rows} {r s : Row} {n : Int}

namespace Net
variable {T : Net F} {i j : D}
variable {a b c : Ray}

noncomputable section
open Classical

def Near (T : Net F) (r s : Row) :=
  r=s ∨ ∃ a, T.ok a ∧ T.home a = r ∧ T.home a.rev = s

theorem Touch.near (ha : T.ok a) (h : T.Touch a r) : T.Near r (T.home a) := by
  by_cases k : r = T.home a
  · exact Or.inl k
  obtain ⟨b,hb,g,y⟩ := touch_neighbor ha h k
  exact Or.inr ⟨b.rev,hb.rev,y,by rw [Ray.rev_rev,g]⟩

theorem meet_face (ha : T.ok a) (hb : T.ok b)
    (s : T.home b.rev = T.home a) (t : T.home (T.spin b).rev = T.home a.rev) :
    T.Touch a (T.home b) := by
  have g := (triple hb).rotate
  have h := determined g.first ha ((next_vertex hb).trans s) (g.neighbor.trans t)
  rw [<-h,touch_turn hb.side,touch_turn hb]
  exact T.touch_at b

theorem four_adjacent (hb : T.ok b) (hc : T.ok c) (e : T.home c = T.home b)
    (v : T.val b = 4) (k : T.base b.rev ≠ T.base c.rev) :
    T.spin b = c ∨ T.spin c = b := by
  rw [across,across,same_origin hc hb e] at k
  have l : b.2 ≠ c.2 := by intro m; exact k (by rw [m])
  obtain ⟨i,lt,rfl⟩ := relative hb hc e
  have j : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
  rcases j with rfl|rfl|rfl|rfl
  · exact absurd rfl l
  · exact Or.inl rfl
  · exact absurd (show b.2=(T.spin (T.spin b)).2 by rw [spin_snd,spin_snd,Bool.not_not]) l
  · have w := hb.read.2;rw [v] at w
    exact Or.inr w

theorem common_near (ha : T.ok a) (v : deg r=4)
    (s : T.Near r (T.home a)) (t : T.Near r (T.home a.rev)) :
    T.Touch a r ∨ T.Touch a.rev r := by
  rcases s with s|⟨b,hb,rfl,s⟩
  · exact Or.inl (Or.inl s)
  rcases t with t|⟨c,hc,e,t⟩
  · exact Or.inr (Or.inl t)
  have y : T.base b.rev ≠ T.base c.rev := by
    rw [same_origin hb.rev ha s,same_origin hc.rev ha.rev t]
    exact T.base_ne a
  rcases four_adjacent hb hc e v y with w|w
  · exact Or.inl (meet_face ha hb s (by rw [w,t]))
  · rw [<-e]
    exact Or.inr (meet_face ha.rev hc t (by rw [w,Ray.rev_rev,s]))
end


end Net
end Crown.Frame
