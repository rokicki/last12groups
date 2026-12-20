import Crown.Replace
/-! Recover the marked star from a concrete word with mark bits. -/
namespace Crown.Frame
open List Col
open Class12 (D Row Rows Paint par par_perm Integral Exact roll roll_perm
  Motion Rotates Rotations on_set injective_on map_extends nodup_cons_parts
  row_sub allperm par_point par_map par_xor par_agree)
variable {d : Job} {F : Frame d} {u : F.Names} {P Q : Rows} {r s : Row} {n : Int}


structure Dot where
  tone : Tone
  mark : Bool
  deriving DecidableEq, Inhabited, Repr

abbrev Star := List Dot

def Clue.dot (c : Col) (four : Bool) (p q : Clue) : Dot :=
  let t := if four then twin p.after (mate p.far p.prior)
    else if p.mark then twin p.after (mate c p.prior)
    else if q.mark then twin p.after (mate c q.after)
    else Tone.one p.after
  ⟨t,p.mark⟩

def Clues.draw (c : Col) (p : Clues) : Star :=
  zipWith (Clue.dot c (p.length==4)) p (roll p)

def follows (c : Col) (p q : Clue) :=
  p.far == nextCol p.pos c && q.pos == !p.pos && q.prior == p.after

def Clues.direct (c : Col) (h : Bool) (p : Clues) : Bool :=
  (p.headD default).pos == h && circuit (follows c) p

theorem Clue.shade (c : Col) (b : Bool) (p q : Clue) :
    (Clue.dot c b p q).tone.has p.after := by
  simp only [Clue.dot]
  cases b <;> cases p.mark <;> cases q.mark <;> simp

@[simp] theorem Clues.draw_length (c : Col) (p : Clues) :
    (Clues.draw c p).length=p.length := by
  rw [Clues.draw,length_zipWith,(roll_perm p).length_eq,Nat.min_self]

theorem draw_map {α : Type} {L : List α} {v : α -> α} (e : L.map v=roll L)
    (f : α -> Clue) (c : Col) :
    Clues.draw c (L.map f) = L.map (fun a => Clue.dot c (L.length==4) (f a) (f (v a))) := by
  have k : roll (L.map f) = (L.map v).map f := by rw [e];cases L <;> simp [roll]
  rw [Clues.draw,length_map,k,map_map,zipWith_map,zipWith_self]
  rfl

theorem indexed {α β : Type} [DecidableEq α] [Inhabited β] {l : List α} {m : List β}
    (h : l.Nodup) (e : l.length=m.length) : ∃ f : α -> β, m=l.map f := by
  induction l generalizing m with
  | nil => exact ⟨fun _ => default,length_eq_zero_iff.mp e.symm⟩
  | cons a l ih =>
    obtain _|⟨b,m⟩ := m
    · simp at e
    rcases nodup_cons.mp h with ⟨n,t⟩
    obtain ⟨f,rfl⟩ := ih t (Nat.succ.inj e)
    refine ⟨fun u => if u=a then b else f u,?_⟩
    rw [map_cons,ite_eq_left rfl,cons.injEq]
    exact ⟨rfl,map_congr_left (fun u k => (ite_eq_right (fun e : u=a => n (e ▸ k))).symm)⟩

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

def dot (T : Net F) (a : Ray) : Dot := ⟨T.offer a,T.val a.rev == 4⟩
def star (T : Net F) (a : Ray) : Star := (T.ring a).map T.dot

theorem closes (ha : T.ok a) : (T.ring a).map T.spin = roll (T.ring a) :=
  walk_closed ha.read.2

@[simp] theorem ring_len (T : Net F) (a : Ray) : (T.ring a).length=T.val a := walk_length _ _ _
@[simp] theorem star_len (T : Net F) (a : Ray) : (T.star a).length=T.val a := by simp [star]

theorem on_ring (ha : T.ok a) (m : b ∈ T.ring a) : T.ok b ∧ T.home b=T.home a := by
  have k := ha.read.1.subset m
  exact ⟨fan_ok ha.here.1 k,origin ha.here.1 k⟩

theorem ring_here (ha : T.ok a) : a ∈ T.ring a := (member ha ha).mpr rfl

theorem ring_next (ha : T.ok a) (m : b ∈ T.ring a) : T.spin b ∈ T.ring a :=
  (member ha (on_ring ha m).1.spin).mpr ((spin_home (on_ring ha m).1).trans (on_ring ha m).2)
end


end Net
end Crown.Frame
