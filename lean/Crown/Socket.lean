import Crown.Buckets
/-! The local data visible at both ends of an edge, including which
of the two opposite vertices are fours. -/
namespace Crown.Frame
open List Col
open Class12 (D Row Rows Paint par par_perm Integral Exact roll roll_perm
  Motion Rotates Rotations on_set injective_on map_extends nodup_cons_parts
  row_sub allperm par_point par_map par_xor par_agree)
variable {d : Job} {F : Frame d} {u : F.Names} {P Q : Rows} {r s : Row} {n : Int}


structure Socket where
  col : Col
  pos : Bool
  four : Bool
  mark : Bool
  left : Bool
  right : Bool
  prior : Tone
  after : Tone
  deriving DecidableEq, Hashable, Inhabited, Repr

def socket (i : Col) (h : Bool) (v : Star) : Socket :=
  ⟨i,h,v.length==4,Star.flag v,Star.flag (unroll v),Star.flag (roll v),Star.was v,Star.now v⟩

def Socket.dual (s : Socket) : Socket :=
  ⟨nextCol s.pos s.col,!s.pos,s.mark,s.four,s.right,s.left,s.after,s.prior⟩

def lowStars (d : Job) (i : Col) (h : Bool) := fourStars i h ++ shortStars d i h 6
abbrev Who := Col × Bool × Star
def types (d : Job) : List Who :=
  colors.flatMap (fun i => signs.flatMap (fun h =>
    (lowStars d i h).map (fun v => (i,h,v))))

def whoKey (x : Who) := socket x.1 x.2.1 x.2.2
abbrev Catalog := Std.HashMap Socket (List Star)
def catalog (d : Job) : Catalog := gather whoKey (fun x => x.2.2) (types d)

def neighbors (m : Catalog) (s : Socket) :=
  if s.mark then choices m s.dual else []::choices m s.dual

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

def thin (T : Net F) (a : Ray) := if T.val a ≤ 6 then T.star a else []
def sock (T : Net F) (a : Ray) := socket (T.base a) a.2 (T.star a)

theorem corner_mark (ha : T.ok a) :
    T.val (T.prev a.rev).rev=T.val (T.spin a).rev := by
  rw [prev,Ray.rev_rev]
  exact congrArg deg (triple ha).rotate.neighbor

theorem current (ha : T.ok a) :
    T.sock a =
      ⟨T.base a,a.2,T.val a==4,T.val a.rev==4,T.val (T.prev a).rev==4,
        T.val (T.spin a).rev==4,T.offer a.rev,T.offer a⟩ := by
  simp only [sock,socket,star_len,<-spin_star ha,<-prev_star ha,
    star_now ha,star_flag ha,star_flag ha.spin,star_flag ha.prev,star_was ha]

theorem dual_sock (ha : T.ok a) : (T.sock a).dual = T.sock a.rev := by
  have j := corner_mark ha.rev
  rw [Ray.rev_rev] at j
  rw [current ha,current ha.rev,Socket.dual,corner_mark ha,j,Ray.rev_rev,Ray.rev_snd,across]
  rfl

theorem short_type (ha : T.ok a) (v : T.val a ≤ 6) : T.star a ∈ lowStars d (T.base a) a.2 := by
  have p := ha.size
  have y : T.val a = 4 ∨ T.val a = 6 := by unfold val deg at *; omega
  rw [lowStars,mem_append]
  rcases y with y|y
  · exact Or.inl (star_four ha y)
  · have k := star_mem ha (by split <;> omega)
    rw [y,stars,ite_eq_right (by decide : ¬6=4)] at k
    exact Or.inr k

theorem thin_choice (ha : T.ok a) :
    T.thin a.rev ∈ neighbors (catalog d) (T.sock a) := by
  rw [thin,neighbors,dual_sock ha]
  have w : (T.sock a).mark = (T.val a.rev==4) := by rw [current ha]
  rw [w]
  by_cases h : T.val a.rev ≤ 6
  · rw [ite_eq_left h]
    have z : (T.base a.rev,a.rev.2,T.star a.rev) ∈ types d :=
      mem_flatMap.mpr ⟨_,in_colors _,mem_flatMap.mpr ⟨_,in_signs _,
        mem_map.mpr ⟨_,short_type ha.rev h,rfl⟩⟩⟩
    have g : T.star a.rev ∈ choices (catalog d) (T.sock a.rev) :=
      gather_mem whoKey (fun x => x.2.2) z
    split
    · exact g
    · exact mem_cons_of_mem _ g
  · rw [ite_eq_right h]
    have z : (T.val a.rev==4) = false := by simp [show T.val a.rev≠4 by omega]
    rw [z];exact mem_cons_self

theorem thin_spin (ha : T.ok a) : T.thin (T.spin a)=roll (T.thin a) := by
  rw [thin,thin,spin_val ha,spin_star ha];split <;> rfl

theorem thin_prev (ha : T.ok a) : T.thin (T.prev a)=unroll (T.thin a) := by
  rw [thin,thin,prev_val ha,prev_star ha];split <;> rfl

theorem thin_full (h : T.val a ≤ 6) : T.thin a=T.star a := ite_eq_left h

theorem thin_len (_ha : T.ok a) : (T.thin a).length = if T.val a ≤ 6 then T.val a else 0 := by
  rw [thin];split <;> simp
end


end Net
end Crown.Frame
