import Crown.Grow

/-! The two operations on a hole in the original triangulation. -/
namespace Crown.Frame
open List Col
open Class12 (D Row Rows Paint par par_perm Integral Exact roll roll_perm
  Motion Rotates Rotations on_set injective_on map_extends nodup_cons_parts
  row_sub allperm par_point par_map par_xor par_agree)
variable {d : Job} {F : Frame d} {u : F.Names} {P Q : Rows} {r s : Row} {n : Int}

namespace Net
variable {T : Net F} {i j : D}
variable {a b c : Ray}

open Tile Loop
variable {I J : List Tile} {t : Tile}

variable {L M N : Loop} {f : Account} {R W : List Port} {A B C : Port} {e j₀ : Ray} {l : Ink} {h : Bool}

theorem Hole.rise (w : T.Hole (A::C::R) (e::c::L) f P)
    (ne : e.rev ∉ e::c::L) (g : T.cell e.rev = Tile.mk e.rev a b l)
    (sg : a.2 = h) (q : T.port b = B) :
    T.Hole (plus d h l A::B::plus d h l C::R) (a::b::c::L)
      (enter h l f) ([A.tag,B.tag,C.tag]++P) := by
  obtain ⟨J,t,z,u,p⟩ := expose w mem_cons_self ne
  have tr : Turns (Tile.mk a b e.rev l) t := by
    have k := u.turn
    rw [g] at k
    exact k
  have good := tr.good (z.real _ mem_cons_self).good
  have ink : T.ink b = l := by
    have z := congrArg Tile.c g
    have k := congrArg Tile.ink g
    exact (congrArg T.ink z.symm).trans ((side_ink p.rev).trans k)
  subst h B
  have f0 : T.site.Fits (T.port b) b := ⟨rfl,rfl⟩
  obtain ⟨v,r⟩ := Site.add_side z.rim good f0 (by simp [port,ink])
  have o := Outside.grow (N:=c::L) (L:=[a,b]) (M:=[e]) (by simp) z tr rfl v
  change (Tile.mk a b e.rev l).loop.map T.home = _ at r
  rw [r] at o
  exact o

theorem Hole.fall (w : T.Hole (A::C::B::R) (e::j₀::b::L) f P)
    (ne : e.rev ∉ e::j₀::b::L) (g : T.cell e.rev = Tile.mk e.rev a j₀.rev l)
    (sg : a.2 = h) :
    T.Hole (plus d h l A::plus d h l B::R) (a::b::L)
      (enter h l f) ([A.tag,B.tag,C.tag]++P) := by
  obtain ⟨J,t,z,u,p⟩ := expose w mem_cons_self ne
  have tr : Turns (Tile.mk a j₀.rev e.rev l) t := by
    have k := u.turn
    rw [g] at k
    exact k
  have good := tr.good (z.real _ mem_cons_self).good
  subst h
  obtain ⟨v,r⟩ := Site.add_tip z.rim good
  have o := Outside.grow (N:=b::L) (L:=[a]) (M:=[e,j₀]) (by simp) z tr rfl v
  change (Tile.mk a j₀.rev e.rev l).loop.map T.home = _ at r
  rw [r] at o
  exact o

end Net
end Crown.Frame
