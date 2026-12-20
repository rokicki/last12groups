import Crown.Build
/-! A hole in the original diagram. The exterior retains its own
cells. The counts of corners include all visits on both sides. -/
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
variable {A B : List Tile} {t : Tile}

variable {L M N : Loop} {f : Account} {R W : List Port} {A₀ B₀ C₀ : Port}

structure Outside (T : Net F) (R : List Port) (L : Loop) (f : Account)
    (P : Rows) (J : List Tile) : Prop where
  real : ∀ t ∈ J, T.original t
  full : Complete (L::loops J)
  rim : T.site.Rim R L
  spent : ∀ k, account T.u T.P T.Q k = f k + ledger J k
  counted : T.heap.Perm (P ++ foot T.site J)

def Hole (T : Net F) (R : List Port) (L : Loop) (f : Account) (P : Rows) : Prop :=
  ∃ J, T.Outside R L f P J

theorem Hole.turn (g : R.length = L.length) (w : T.Hole (R++W) (L++M) f P) :
    T.Hole (W++R) (M++L) f P := by
  obtain ⟨J,z⟩ := w
  exact ⟨J,z.real,z.full.turn,z.rim.turn g,z.spent,z.counted⟩

theorem Hole.compare {g : Account} (w : T.Hole R L f P)
    (t : T.Best) (b : Build d R g Q) (value : g (amount d) = f (amount d)) :
    ∃ D : Rows, T.heap.Perm (P++D) ∧ Compare d f g T.heap (Q++D) := by
  obtain ⟨J,z⟩ := w
  obtain ⟨U,I,v,k,u,m⟩ := b T.site J L (fun i h => (z.real i h).good) z.full z.rim
  have a : ledger I (amount d) = T.n := by
    rw [u,value,<-z.spent,bill_account,T.m.value]
  have c := t.test v k a
  have r := c.trim (f:=f) (g:=g) (fun x => by rw [z.spent,u];omega)
  rw [Compare,ahead_perm (Perm.refl T.heap) m] at r
  exact ⟨_,z.counted,r⟩

theorem Hole.tie {g : Account} (w : T.Hole R L f P) (t : T.Best) (b : Build d R g Q)
    (eq : ∀ k, g k = f k) : ∃ D : Rows, T.heap.Perm (P++D) ∧ ¬ Ahead T.heap (Q++D) := by
  obtain ⟨D,h,k⟩ := w.compare t b (eq _)
  simp only [Compare,eq,Int.lt_irrefl,true_and,false_or] at k
  exact ⟨D,h,k⟩

theorem Hole.replace {g : Account} (w : T.Hole R L f P) (e : ∀ k, f k = g k)
    (p : P.Perm Q) : T.Hole R L g Q := by
  obtain ⟨J,z⟩ := w
  exact ⟨J,z.real,z.full,z.rim,by intro x; rw [<-e,z.spent],z.counted.trans (p.append_right _)⟩

theorem find_tile (real : ∀ t ∈ A, T.original t) (mem : a ∈ (loops A).flatten) :
    ∃ t J, A.Perm (t::J) ∧ Turns (T.cell a) t ∧ T.ok a := by
  obtain ⟨l,h,p⟩ := mem_flatten.mp mem
  obtain ⟨t,k,rfl⟩ := mem_map.mp h
  obtain ⟨g,u⟩ := (real _ k).ray p
  obtain ⟨J,w⟩ := pluck k
  exact ⟨t,J,w,u,g⟩

theorem expose (w : T.Hole R L f P) (l : a ∈ L) (ne : a.rev ∉ L) :
    ∃ J t, T.Outside R L f P (t::J) ∧ Turns (T.cell a.rev) t ∧ T.ok a := by
  obtain ⟨A,h⟩ := w
  have g := h.full.solid.rev _ (show a ∈ (L::loops A : Loops).flatten from mem_append_left _ l)
  obtain ⟨t,J,p,k,b⟩ := find_tile h.real ((mem_append.mp g).resolve_left ne)
  refine ⟨J,t,⟨(allperm p).mp h.real,h.full.reorder (.cons _ (p.map loop)),h.rim,?_,
    h.counted.trans ((foot_perm T.site p).append_left _)⟩,k,b⟩
  exact fun x => by rw [h.spent,ledger_perm p]

end Net
end Crown.Frame
