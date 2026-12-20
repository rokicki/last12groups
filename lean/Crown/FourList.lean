import Crown.Average
/-! All possibilities at a four, anchored at a specified gap. -/
namespace Crown.Frame
open List Col
open Class12 (D Row Rows Paint par par_perm Integral Exact roll roll_perm
  Motion Rotates Rotations on_set injective_on map_extends nodup_cons_parts
  row_sub allperm par_point par_map par_xor par_agree)
variable {d : Job} {F : Frame d} {u : F.Names} {P Q : Rows} {r s : Row} {n : Int}

def fourChoice (i : Col) (h : Bool) (s : Ink) (b : Bool) : Star :=
  let p := mate (nextCol h i) (if b then mate i s else s)
  let u := mate i p
  let f := fun a => Dot.mk (twin a (if b then mate i a else a)) false
  [f s, f u, f (mate i s), f p]

def fourStars (i : Col) (h : Bool) : List Star :=
  inks.flatMap (fun s => signs.map (fourChoice i h s))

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

theorem dot_four (ha : T.ok a) (v : T.val a=4) (hb : T.ok b) (q : T.home b = T.home a) :
    T.dot b = ⟨twin (T.ink b) (if T.kind a then mate (T.base a) (T.ink b)
      else T.ink b),false⟩ := by
  have e := (congrArg deg q).trans v
  have k := offer_at hb (T.touch_at _) e
  rw [dot,k,withFour,q,home_color ha]
  simp [can_iff ha,v,no_two hb e]

theorem star_four (ha : T.ok a) (v : T.val a=4) :
    T.star a ∈ fourStars (T.base a) a.2 := by
  let b := decide (T.kind a)
  have k : T.ink a.rev = mate (nextCol a.2 (T.base a))
      (if b then mate (T.base a) (T.ink a) else T.ink a) := by
    by_cases g : T.kind a
    · have h : b=true := decide_eq_true g
      rw [h,ite_eq_left rfl,<-show T.base a.rev = nextCol a.2 (T.base a) from T.across a]
      exact g
    · rw [ite_eq_right (show ¬b=true from mt of_decide_eq_true g),
        <-show T.base a.rev = nextCol a.2 (T.base a) from T.across a]
      exact (either_kind ha v).mpr g
  refine mem_flatMap.mpr ⟨_,in_inks (T.ink a),mem_map.mpr ⟨_,in_signs b,?_⟩⟩
  have j := opposite ha.spin ((spin_val ha).trans v)
  rw [spin_base ha,back_pair ha v,mate_mate] at j
  have e₁ := spin_home ha
  have e₂ := (spin_home ha.spin).trans e₁
  have e₃ := (spin_home ha.spin.spin).trans e₂
  simp only [star,ring,v,walk,map_cons,map_nil]
  rw [dot_four ha v ha rfl,dot_four ha v ha.spin e₁,dot_four ha v ha.spin.spin e₂,
    dot_four ha v ha.spin.spin.spin e₃,j,opposite ha v,back_pair ha v,k]
  simp [fourChoice,b]
end


end Net
end Crown.Frame
