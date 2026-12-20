import Crown.Spell
/-! The overlap data needed by the numerical certificates. -/
namespace Crown.Frame
open List Col
open Class12 (D Row Rows Paint par par_perm Integral Exact roll roll_perm
  Motion Rotates Rotations on_set injective_on map_extends nodup_cons_parts
  row_sub allperm par_point par_map par_xor par_agree)
variable {d : Job} {F : Frame d} {u : F.Names} {P Q : Rows} {r s : Row} {n : Int}


def meetAt (p q : Clues) (i : Nat) : Bool :=
  let u := Clues.atGap p 0
  let v := Clues.atGap q i
  u.after == v.prior && u.prior == v.after

def banPair (d : Job) (c : Col) (h : Bool) (p q : Clues) (i : Option Nat) (s : Program) :=
  Clues.direct c h p && Clues.direct (nextCol h c) (!h) q &&
    meetAt p q 0 && pairChange d p q i s

def banTri (d : Job) (c : Col) (h : Bool) (p q r : Clues) (s : Program) :=
  Clues.direct c h p && Clues.direct (nextCol h c) h q && Clues.direct (nextCol (!h) c) h r &&
    meetAt p q 1 && meetAt q r 1 && meetAt r p 1 && triChange d p q r s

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

variable {p q w : Clues} {i₀ : Option Nat} {s₀ : Program} {S V : Pick T}

theorem Pick.Around.clues (l : S.Around V (T.home a)) (ha : T.ok a) :
    S.recolor.clues a=V.recolor.clues a := by
  change (T.ring a).map S.recolor.clue=(T.ring a).map V.recolor.clue
  apply map_congr_left
  intro b m
  obtain ⟨hb,h⟩ := on_ring ha m
  have k := l.along hb h
  rw [clue,clue,S.new_ink,S.new_ink,V.new_ink,V.new_ink,k.1,k.2];rfl

theorem Pick.Around.far (l : S.Around V (T.home a.rev)) (ha : T.ok a) : S.Along V a := by
  have k := l.along ha.rev rfl
  rw [Pick.Along,Ray.rev_rev] at k
  exact ⟨k.2,k.1⟩

theorem meet_concrete {k : Nat} (ha : T.ok a) (_hb : T.ok b) (h : k < T.val b)
    (j : T.ray b k = a.rev)
    (u : S.recolor.clues a = p) (v : V.recolor.clues b = q) :
    meetAt p q k ↔ S.Along V a := by
  subst p q
  have t : 0 < S.recolor.val a := Nat.lt_of_lt_of_le (by decide) ha.size
  have m : k < V.recolor.val b := h
  rw [meetAt,gap_data t,gap_data m]
  change (S.recolor.clue a).after == (V.recolor.clue (T.ray b k)).prior &&
    (S.recolor.clue a).prior == (V.recolor.clue (T.ray b k)).after ↔ _
  simp only [j,clue,Ray.rev_rev,Bool.and_eq_true,beq_iff_eq,S.new_ink,V.new_ink]
  rfl

theorem forbid_pair (ha : T.ok a) (t : T.Best)
    (l : Clues.draw (T.base a) p=T.star a)
    (m : Clues.draw (T.base a.rev) q=T.star a.rev)
    (test : banPair d (T.base a) a.2 p q i₀ s₀) : False := by
  simp only [banPair,Bool.and_eq_true] at test
  obtain ⟨⟨⟨e,f⟩,y⟩,z⟩ := test
  obtain ⟨S,u⟩ := ha.spell e l
  obtain ⟨V,v⟩ := ha.rev.spell (by rw [Ray.rev_snd,across]; exact f) m
  have k := (meet_concrete ha ha.rev (by have := ha.rev.size;omega : 0 < T.val a.rev)
    rfl u v).mp y
  apply pair_rule (T:=(S.join V (T.home a)).recolor) (a:=a) ha (t.recolor _) (i:=i₀) (p:=s₀)
  rwa [(S.join_at V _).clues ha,(Pick.join_near ha k).clues ha.rev,u,v]

theorem Triple.forbid_tri (g : T.Triple a b c) (t : T.Best)
    (l : Clues.draw (T.base a) p=T.star a)
    (m : Clues.draw (T.base b) q=T.star b)
    (n : Clues.draw (T.base c) w=T.star c)
    (test : banTri d (T.base a) a.2 p q w s₀) : False := by
  simp only [banTri,Bool.and_eq_true] at test
  obtain ⟨⟨⟨⟨⟨⟨e,f⟩,j⟩,k⟩,r⟩,l₁⟩,z⟩ := test
  obtain ⟨S,u⟩ := g.first.spell e l
  obtain ⟨V,v⟩ := g.middle.spell (by rw [g.color,<-g.same];exact f) m
  obtain ⟨W,y⟩ := g.last.spell (by rw [g.rotate.color,<-g.rotate.same,<-g.same,g.color,next_next]; exact j) n
  have lt {x : Ray} (h : T.ok x) : 1 < T.val x := by have := h.size;omega
  obtain ⟨U,d1,d2,d3⟩ := Pick.triple_join g
    ((meet_concrete g.first g.middle (lt g.middle) g.spoke u v).mp k)
    ((meet_concrete g.middle g.last (lt g.last) g.rotate.spoke v y).mp r)
    ((meet_concrete g.last g.first (lt g.first) g.rotate.rotate.spoke y u).mp l₁)
  apply Triple.tri_rule (T:=U.recolor) (a:=a) (b:=b) (c:=c) g (t.recolor _) (p:=s₀)
  rwa [d1.clues g.first,d2.clues g.middle,d3.clues g.last,u,v,y]
end


end Net
end Crown.Frame
