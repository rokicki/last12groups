import Crown.FourCases
/-! An actual four contributes one of the tested cycles. -/
namespace Crown.Frame
open List Col
open Class12 (D Row Rows Paint par par_perm Integral Exact roll roll_perm
  Motion Rotates Rotations on_set injective_on map_extends nodup_cons_parts
  row_sub allperm par_point par_map par_xor par_agree)
variable {d : Job} {F : Frame d} {u : F.Names} {P Q : Rows} {r s : Row} {n : Int}

namespace One
open Net (hit)


theorem side_mem {p : Place} {m : Catalog} {u v : Guest} {t : Tone}
    (a : u ∈ p.who m) (b : v ∈ p.next.who m) (c : t ∈ p.rims u v) :
    (v,t) ∈ choices (p.sideTable m) u :=
  gather_mem Prod.fst Prod.snd (u:=(u,v,t)) (L:=_)
    (over_cases a (over_cases b (mem_map.mpr ⟨_,c,rfl⟩)))

def SideOK (m : Catalog) (p : Place) (a b : Piece) :=
  a.atGap ∈ p.who m ∧ b.atGap ∈ p.next.who m ∧ a.outer ∈ p.rims a.atGap b.atGap

theorem SideOK.ok {m : Catalog} {p : Place} {a b : Piece} (e : SideOK m p a b) :
    (b.atGap,a.outer) ∈ choices (p.sideTable m) a.atGap := side_mem e.1 e.2.1 e.2.2

attribute [local irreducible] Place.sideTable Place.who Place.rims catalog fourTest
theorem run_four {B : Book} {E : Ends} {p : Place} {a b c d : Piece}
    (t : allFours B E) (h : p.w ∈ fourStars p.i p.h)
    (r : SideOK (catalog .C1) p a b)
    (s : SideOK (catalog .C1) p.next b c)
    (v : SideOK (catalog .C1) p.next.next c d)
    (w : SideOK (catalog .C1) p.next.next.next d a) : fourTest B E p a b c d := by
  simp only [allFours,all_eq_true,fourChecks] at t
  have k := t p.i (in_colors _) p.h (in_signs _) p.w h a.atGap r.1 _ r.ok _ s.ok _ v.ok _ w.ok
  simpa only [bne_self_eq_false,Bool.false_or] using k

theorem interpret_four {B : Book} {E : Ends} {p : Place} {a b c d : Piece}
    (t : fourTest B E p a b c d)
    (r : B.supplies (bill p d a b))
    (s : B.supplies (bill p.next a b c))
    (v : B.supplies (bill p.next.next b c d))
    (w : B.supplies (bill p.next.next.next c d a)) :
    let i := B.direct (bill p d a b)
    let j := B.direct (bill p.next a b c)
    let k := B.direct (bill p.next.next b c d)
    let l := B.direct (bill p.next.next.next c d a)
    2*scale ≤ i+j+k+l ∧
    (p.beginAt c d -> E.start (p.rimKey a b) ≤ k+j) ∧
    (p.finishAt c d -> E.stop (p.rimKey a b) ≤ l+i) := by
  simp only [fourTest,r,s,v,w,Bool.and_self,Bool.not_true,Bool.false_or,
    Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at t
  exact ⟨t.1.1,fun x => t.1.2.resolve_left (by simp [x]),fun x => t.2.resolve_left (by simp [x])⟩
end One
end Crown.Frame
