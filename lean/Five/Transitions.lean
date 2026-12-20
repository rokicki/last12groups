import Five.Least

/-! Reconstruct the actual stars from the labels on an expanded walk.
This also works after any cyclic change of starting point. -/
namespace Crown.Frame.Sight
open List Col
variable {α : Type} {u v : Nat} {c : Col} {s t : Tone}

open Class12 (roll)


theorem rotate_append (p q : List α) : advance roll (p++q) p.length = q++p := by
  induction p generalizing q with
  | nil => simp [advance]
  | cons a p ih =>
    rw [length_cons,advance,← advance_self roll,cons_append,Class12.roll,append_assoc,ih,append_assoc]
    rfl

end Crown.Frame.Sight

namespace Crown.Frame
open List Col
open Class12 (D Row Rows Paint par par_perm Integral Exact roll roll_perm
  Motion Rotates Rotations on_set injective_on map_extends nodup_cons_parts
  row_sub allperm par_point par_map par_xor par_agree)

namespace Net
variable {T : Net five} {i j : D}
variable {a b c : Ray}

noncomputable section
open Classical

open Sight
variable {i0 : Col}
variable {sense : Bool} {axis : Col}

variable {k : Nat} {w : List Nat}

variable {i : Col} {h : Bool} {B : Bans}

variable {C : Registry} {H : Hub} {v u0 : Reader} {l : List Reader} {j : Nat}


theorem token_star (ha : T.ok a) :
    restar (T.base a) true ((T.tokens a).map Glyph.dot) = T.star a := by
  have e : (T.tokens a).map Glyph.dot = T.viewStar (T.base a) true a := by
    rw [viewStar,tokens,map_map]
    change (T.ring a).map _ = (T.ring a).map _
    apply map_inj_left.mpr
    intro b h
    have k := same_origin (on_ring ha h).1 ha (on_ring ha h).2
    change Dot.mk _ (T.viewEnd (T.base b) true b.rev).four = _
    rw [viewEnd_four]
    simp only [tokenAt,viewDot,k];rfl
  rw [e,restore_view ha]

theorem token_degree (ha : T.ok a) :
    (T.tokenAt a).degree = min (T.val a.rev) 8 := by
  have z := even_val ha.rev
  unfold even4 at z
  simp only [tokenAt,Glyph.degree,viewEnd]
  split
  next h =>
    have e : ¬(T.viewStar (T.base a) true a.rev).isEmpty := by
      simp only [isEmpty_iff]
      intro r
      have l := T.view_len (T.base a) true a.rev
      rw [r,length_nil] at l;omega
    rw [ite_eq_right e,view_len];omega
  · simp;omega

theorem tokens_known (ha : T.ok a) : T.known a ((T.tokens a).map Glyph.degree) := by
  intro j e
  right
  rw [degreeAt,tokens,map_map,ring,getElem?_map,getElem?_eq_getElem (by simp [e]),walk_get e]
  exact token_degree (ha.adv j)

theorem token_clear (t : T.Ready C) (ha : T.ok a) :
    cutHere C.bans (T.base a) (T.tokens a) := by
  have u : head (T.tokens a) = T.tokenAt a := ring_head ha _
  rw [cutHere,token_star ha,u]
  exact Bool.and_eq_true_iff.mpr ⟨by rw [tokenAt,viewEnd_restore ha.rev];exact side_clear t.avoid ha,
    permitted t.best ha (tokens_known ha)⟩

theorem tokens_advance (ha : T.ok a) (k : Nat) :
    advance roll (T.tokens a) k = T.tokens (T.ray a k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [advance,ih,tokens,tokens,Class12.roll_map,← spin_ring (ha.adv k)];rfl

theorem tokens_clear (t : T.Ready C) (ha : T.ok a) : noCut C.bans (T.tokens a) := by
  refine any_eq_true.mpr ⟨_,in_colors (T.base a),all_eq_true.mpr ?_⟩
  intro b h
  obtain ⟨k,_,rfl⟩ := walk_in.mp h
  rw [tokens_advance ha,← same_origin (ha.adv k) ha (ha.loc k)]
  exact token_clear t (ha.adv k)

theorem tokens_clear_from {p q : List Glyph} (t : T.Ready C) (ha : T.ok a) (h : T.tokens a=p++q) :
    noCut C.bans (q++p) := by
  rw [← rotate_append,← h,tokens_advance ha]
  exact tokens_clear t (ha.adv _)

theorem Ride.long_tokens {P : Fees} {G : Graph} (r : T.Ride C v j) (e : j=0) :
    ((T.trip C v j).arcs P G).map Arc.glyph = T.tokens v.1 := by
  have w := (r.long e).2
  simp only [Sight.Loop.arcs,map_map,Sight.Loop.weighted,Function.comp_def,trip,
    e,↓reduceIte,positioned,w]
  change (range _).map (fun k => T.tokenAt (T.pace true v.1 k)) = _
  rw [← Function.comp_def,← map_map,pace_course r.ok];rfl

end


end Net
end Crown.Frame
