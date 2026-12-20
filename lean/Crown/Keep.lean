import Crown.Port
/-! Sites may be changed away from the edges in use. -/
namespace Crown.Frame
open List Col
open Class12 (D Row Rows Paint par par_perm Integral Exact roll roll_perm
  Motion Rotates Rotations on_set injective_on map_extends nodup_cons_parts
  row_sub allperm par_point par_map par_xor par_agree)
variable {d : Job} {F : Frame d} {u : F.Names} {P Q : Rows} {r s : Row} {n : Int}

open Tile Loop
variable {S U : Site F} {a b c e : Ray} {L M N : Loop} {K : Loops}
variable {R W : List Port} {A B C : Port} {t : Tile} {J : List Tile} {m : Int}

namespace Site

structure Same (S U : Site F) (a : Ray) : Prop where
  col : U.col a = S.col a
  tag : U.tag a = S.tag a
  far : U.tag a.rev = S.tag a.rev
  mid : U.mid a = S.mid a

def Keep (S U : Site F) (L : Loop) := ∀ a ∈ L, S.Same U a

theorem Same.refl (S : Site F) (a : Ray) : S.Same S a := ⟨rfl,rfl,rfl,rfl⟩
theorem Same.symm (h : S.Same U a) : U.Same S a :=
  ⟨h.col.symm,h.tag.symm,h.far.symm,h.mid.symm⟩
theorem Same.rev (h : S.Same U a) : S.Same U a.rev :=
  ⟨by rw [U.col_rev,S.col_rev,h.col],h.far,by rw [Ray.rev_rev];exact h.tag,h.mid⟩

theorem Same.fits (h : S.Same U a) (p : S.Fits A a) : U.Fits A a :=
  ⟨h.col.trans p.1,h.tag.trans p.2⟩
theorem Same.join (h : S.Same U a) (k : S.Same U b) (p : S.Join a b n) : U.Join a b n :=
  ⟨h.rev.col.trans (p.color.trans k.col.symm),h.far.trans (p.tag.trans k.tag.symm),
    by rw [h.mid,k.col,k.mid,p.frame]⟩

@[simp] theorem keep_cons : S.Keep U (a::L) ↔ S.Same U a ∧ S.Keep U L := forall_mem_cons
@[simp] theorem keep_app : S.Keep U (L++M) ↔ S.Keep U L ∧ S.Keep U M := forall_mem_append
theorem Keep.perm (h : S.Keep U L) (p : L.Perm M) : S.Keep U M := (allperm p).mp h

theorem Keep.trans {V : Site F} (h : S.Keep U L) (k : U.Keep V L) : S.Keep V L := by
  intro a m
  have i := h _ m
  have j := k _ m
  exact ⟨j.col.trans i.col,j.tag.trans i.tag,j.far.trans i.far,j.mid.trans i.mid⟩

theorem Keep.rim (h : S.Keep U L) (p : S.Rim R L) : U.Rim R L := by
  have span {a b : Ray} {L : Loop} {R : List Port} {n : Int} (h : S.Keep U L)
      (e : S.Same U a) (f : S.Same U b) (p : S.Span a R L b n) : U.Span a R L b n := by
    induction R generalizing a L with
    | nil =>
      cases L
      · exact e.join f p
      · exact False.elim p
    | cons A R ih =>
      cases L with
      | nil => exact False.elim p
      | cons c L =>
        obtain ⟨t,k⟩ := keep_cons.mp h
        exact ⟨t.fits p.1,e.join t p.2.1,ih k t p.2.2⟩
  cases R <;> cases L <;> first | exact False.elim p | skip
  obtain ⟨t,k⟩ := keep_cons.mp h
  exact ⟨t.fits p.1,span k t t p.2⟩

theorem Keep.good (h : S.Keep U t.loop) (p : Good S t) : Good U t := by
  have a := h t.a (by simp [loop])
  have b := h t.b (by simp [loop])
  have c := h t.c (by simp [loop])
  exact ⟨p.ab,p.bc,by rw [b.col];exact a.join b p.edge1,
    by rw [c.col];exact b.join c p.edge2,by rw [a.col];exact c.join a p.edge3⟩

theorem Keep.valid (h : S.Keep U (loops J).flatten) (p : Valid S J) : Valid U J := by
  intro t m
  apply Keep.good _ (p t m)
  exact fun _ k => h _ (mem_flatten.mpr ⟨_,mem_map_of_mem m,k⟩)

theorem Keep.foot (h : S.Keep U (loops J).flatten) : Tile.foot S J = Tile.foot U J :=
  map_inj_left.mpr (fun _ m => (h _ m).tag.symm)

theorem Same.trans {V : Site F} (h : S.Same U a) (k : U.Same V a) : S.Same V a :=
  ⟨k.col.trans h.col,k.tag.trans h.tag,k.far.trans h.far,k.mid.trans h.mid⟩

def write (S : Site F) (a : Ray) (i : Col) (r s : Row) (g : F.G) : Site F where
  u j := if j=a.1 then (if a.2 then i else pred i,g) else S.u j
  tag b := if b.1=a.1 then (if b.2=a.2 then r else s) else S.tag b

theorem write_spec (S : Site F) (a : Ray) (i : Col) (r s : Row) (g : F.G) :
    let U := S.write a i r s g
    U.col a = i ∧ U.tag a = r ∧ U.tag a.rev = s ∧ U.mid a = g := by
  obtain ⟨j,_|_⟩ := a <;> simp [write,col,mid]

theorem write_off (S : Site F) {a b : Ray} (i : Col) (r s : Row) (g : F.G)
    (k : b.1 ≠ a.1) : S.Same (S.write a i r s g) b := by
  constructor <;> simp [col,mid,write,k]

theorem write_keeps (S : Site F) {a : Ray} (i : Col) (r s : Row) (g : F.G)
    (k : a.1 ∉ edges L) : S.Keep (S.write a i r s g) L :=
  fun _ h => S.write_off _ _ _ _ (fun e => k (mem_map.mpr ⟨_,h,e⟩))

end Site
end Crown.Frame
