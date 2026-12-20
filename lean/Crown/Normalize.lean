import Crown.AllRays
/-! A legal triangle can be put into either original row format. -/
namespace Crown.Frame
open List Col
open Class12 (D Row Rows Paint par par_perm Integral Exact roll roll_perm
  Motion Rotates Rotations on_set injective_on map_extends nodup_cons_parts
  row_sub allperm par_point par_map par_xor par_agree)
variable {d : Job} {F : Frame d} {u : F.Names} {P Q : Rows} {r s : Row} {n : Int}

namespace Tile
variable {S : Site F} {a b c : Ray} {s₀ : Ink} {t : Tile} {A B : List Tile}

open Loop Net

theorem Good.to_x (g : Good S t) : ∃ h, Turns h t ∧ S.col h.a = x := by
  have e : S.col t.a = x ∨ S.col t.b = x ∨ S.col t.c = x := by
    rw [g.one,g.two]
    cases S.col t.a <;> cases t.pos <;> decide
  rcases e with k|k|k
  · exact ⟨_,Or.inl rfl,k⟩
  · exact ⟨_,Or.inr (Or.inl rfl),k⟩
  · exact ⟨_,Or.inr (Or.inr rfl),k⟩

def standard (t : Tile) : Row :=
  if t.pos then [t.a.1,t.b.1,t.c.1] else [t.c.1,t.b.1,t.a.1]

theorem Good.format (g : Good S t) : t.loop = order t.pos t.standard := by
  obtain ⟨⟨i,p⟩,⟨j,q⟩,⟨k,l⟩,s⟩ := t
  have a : p=q := g.ab
  have b : q=l := g.bc
  subst q l
  cases p <;> rfl

theorem Good.pos_form {i j k : D} (g : Good S (Tile.mk (outs i) (outs j) (outs k) s₀))
    (e : (S.u i).1 = x) :
    [i,j,k].map S.u = F.face (S.u i).2 s₀ := by
  have b : (S.u j).1 = succ (S.u i).1 := g.one
  have c : (S.u k).1 = pred (S.u i).1 := g.two
  rw [e] at b c
  have p : F.go (S.u i).2 (S.u j).1 (entry d s₀ (S.u j).1) = (S.u j).2 := g.edge1.frame
  have q : F.go (S.u j).2 (S.u k).1 (entry d s₀ (S.u k).1) = (S.u k).2 := g.edge2.frame
  rw [b] at p
  rw [c] at q
  simp only [map_cons,map_nil,face,cons.injEq,and_true]
  exact ⟨Prod.ext e rfl,Prod.ext b p.symm,Prod.ext c (by change (S.u k).2 = F.go _ z _; rw [<-q,<-p];rfl)⟩

theorem Good.neg_form {i j k : D} (g : Good S (Tile.mk (ins k) (ins j) (ins i) s₀))
    (e : succ (S.u k).1 = x) :
    [i,j,k].map S.u = F.face (S.u i).2 s₀ := by
  have b : succ (S.u j).1 = pred (succ (S.u k).1) := g.one
  have a : succ (S.u i).1 = succ (succ (S.u k).1) := g.two
  rw [e] at b a
  have u {i j} (h : succ i = j) : i=pred j := by rw [<-h,pred_succ]
  have p : F.go (S.u k).2 (succ (S.u j).1) (-entry d s₀ (succ (S.u j).1)) =
      (S.u j).2 := g.edge1.frame
  have q : F.go (S.u j).2 (succ (S.u i).1) (-entry d s₀ (succ (S.u i).1)) =
      (S.u i).2 := g.edge2.frame
  rw [b] at p
  rw [a] at q
  have r := go_inv p
  have t := go_inv q
  rw [Int.neg_neg] at r t
  simp only [map_cons,map_nil,face,cons.injEq,and_true]
  exact ⟨Prod.ext (u a) rfl,Prod.ext (u b) t.symm,Prod.ext (u e) (by change (S.u k).2 = F.go _ z _;rw [<-r,<-t];rfl)⟩

theorem Good.form (g : Good S t) (h : S.col t.a = x) :
    ∃ k, t.standard.map S.u = F.face k t.ink := by
  obtain ⟨⟨i,p⟩,⟨j,q⟩,⟨k,l⟩,s⟩ := t
  have a : p=q := g.ab
  have b : q=l := g.bc
  subst q l
  cases p
  · exact ⟨_,Good.neg_form g h⟩
  · exact ⟨_,Good.pos_form g h⟩

end Tile
end Crown.Frame
