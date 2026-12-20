import Crown.Central

namespace Crown.Frame
open List Col
open Class12 (D Row Rows Paint par par_perm Integral Exact roll roll_perm
  Motion Rotates Rotations on_set injective_on map_extends nodup_cons_parts
  row_sub allperm par_point par_map par_xor par_agree)
variable {d : Job} {F : Frame d} {u : F.Names} {P Q : Rows} {r s : Row} {n : Int}

namespace One
open Net (hit)


theorem moved_rect (i : Col) (h : Bool) {n : Nat} (v : n<6) :
    let w := advance roll (rectangle i h) n
    looksRect i ⟨w,1⟩ ∧ Star.now w≠zeroPair ∧
    (w=rectangle i (advance Bool.not h n) -> n=0) := by
  suffices ∀ k : Fin 6,
      let w := advance roll (rectangle i h) k.val
      looksRect i ⟨w,1⟩ ∧ Star.now w≠zeroPair ∧
      (w=rectangle i (advance Bool.not h k.val) -> k.val=0) from
    this ⟨n,v⟩
  cases i <;> cases h <;> decide +kernel

end One
end Crown.Frame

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

open Crown.Frame.One


theorem star_walk (ha : T.ok a) (n : Nat) :
    T.star (T.ray a n)=advance roll (T.star a) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change T.star (T.spin (T.ray a n))=_
    rw [spin_star (ha.adv n),ih];rfl

theorem spin_sign (T : Net F) (a : Ray) (n : Nat) :
    (T.ray a n).2=advance Bool.not a.2 n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (T.spin (T.ray a n)).2=_
    rw [spin_snd,ih];rfl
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


theorem Rect.shift (p : T.Rect a) (ha : T.ok a) (hb : T.ok b)
    (k : T.home b=T.home a) :
    looksRect (T.base b) (T.guest b) ∧ T.offer b≠zeroPair ∧ (T.Rect b -> b=a) := by
  obtain ⟨n,v,rfl⟩ := relative ha hb k
  rw [p.val6] at v
  have z := moved_rect (T.base a) a.2 v
  have m : T.val (T.ray a n)=6 := (congrArg deg k).trans p.val6
  rw [same_origin hb ha k,<-star_now hb,Rect,same_origin hb ha k,spin_sign,guest,host,
    cutStar,star_len,ite_eq_left (Nat.le_of_eq m),star_walk ha,show T.star a=_ from p]
  exact ⟨z.1,z.2.1,fun h => by rw [z.2.2 h];rfl⟩

theorem Rect.hidden (p : T.Rect a) (ha : T.ok a) : ¬T.exposed a := by
  rintro ⟨_,b,hb,k,y⟩
  exact (p.shift ha hb k).2.1 y

theorem Rect.plain_first (p : T.Rect a) (ha : T.ok a) : T.plain a := by
  apply is_plain ha
  rw [<-star_now ha,show T.star a=_ from p];rfl

theorem exposed.move (p : T.exposed a) (k : T.home b=T.home a) : T.exposed b := by
  obtain ⟨u,c,hc,g,v⟩ := p
  exact ⟨by rw [val,k];exact u,c,hc,g.trans k.symm,v⟩

theorem exposed.no_rect (p : T.exposed a) (ha : T.ok a) : ¬T.Rect a :=
  fun h => h.hidden ha p

theorem Rect.only (p : T.Rect a) (ha : T.ok a) (hb : T.ok b)
    (k : T.home b=T.home a) (z : T.Rect b) : b=a := (p.shift ha hb k).2.2 z
end


end Net
end Crown.Frame
