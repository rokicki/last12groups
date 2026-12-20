import Five.Keys

/-! Encode a spoke by a shared unsigned number and a direction.
The number retains the four degree flags. -/
namespace Crown.Frame.Sight
open List Col
variable {α : Type} {u v : Nat} {c : Col} {s t : Tone}

open Class12 (roll)


def Key.marked (g : Key) (m : Nat) : Edge :=
  ⟨⟨g.a,m / 1 % 2 == 1⟩,⟨g.b,m / 2 % 2 == 1⟩,⟨g.l,m / 4 % 2 == 1⟩,⟨g.r,m / 8 % 2 == 1⟩,
   g.p,g.q,g.e,g.f⟩

theorem Edge.recover (d : Edge) : d.key.marked d.mask = d := by
  rcases d with ⟨⟨_,a⟩,⟨_,b⟩,⟨_,l⟩,⟨_,r⟩,_⟩
  cases a <;> cases b <;> cases l <;> cases r <;>
    simp only [key,Key.marked,mask,Edge.mk.injEq,Wing.mk.injEq,true_and,and_true] <;> decide

theorem Edge.small (d : Edge) : d.mask < 16 := by
  unfold mask
  have k (b : Bool) : b.toNat ≤ 1 := by cases b <;> decide
  have := k d.a.heavy;have := k d.b.heavy;have := k d.l.heavy;have := k d.r.heavy
  omega

def indexOf (D : Book Key) (p : Edge) := 16 * D.ix p.key + p.mask
def decode (D : Book Key) (n : Nat) := (D.get (n/16)).marked (n%16)
def encode (D : Book Key) (p : Edge) (h : Bool) := signed h (indexOf D p : Int)

theorem mainIndex (D : Book Key) (p : Edge) : indexOf D p / 16 = D.ix p.key := by
  have := p.small;unfold indexOf;omega

theorem recoverIndex {D : Book Key} {p : Edge} (u : D.hit p.key) :
    decode D (indexOf D p) = p := by
  have v : indexOf D p % 16 = p.mask := by have := p.small;unfold indexOf;omega
  rw [decode,mainIndex,v,(Book.found u).2,p.recover]

@[simp] theorem magnitude (h : Bool) (i : Nat) : (signed h (i : Int)).natAbs = i := by
  cases h <;> simp [signed]

@[simp] theorem opposite (h : Bool) (i : Int) : signed (!h) i = - signed h i := by
  cases h <;> simp [signed]

end Crown.Frame.Sight

namespace Crown.Frame
open List Col
open Class12 (D Row Rows Paint par par_perm Integral Exact roll roll_perm
  Motion Rotates Rotations on_set injective_on map_extends nodup_cons_parts
  row_sub allperm par_point par_map par_xor par_agree)
variable {F : Frame .C5} {u : F.Names} {P Q : Rows} {r s : Row} {n : Int}

namespace Net
variable {T : Net F} {i j : D}
variable {a b c : Ray}

noncomputable section
open Classical

open Sight
variable {i0 : Col}
variable {sense : Bool} {axis : Col}

variable {k : Nat} {w : List Nat}

variable {i : Col} {h : Bool} {B : Bans}


variable {D : Sight.Book Key}

def number (T : Net F) (D : Sight.Book Key) (a : Ray) :=
  Sight.indexOf D (T.identifier a)
def ticket (T : Net F) (D : Sight.Book Key) (a : Ray) :=
  signed a.2 (T.number D a : Int)

@[simp] theorem ticket_abs (T : Net F) (D : Sight.Book Key) (a : Ray) :
    (T.ticket D a).natAbs = T.number D a := magnitude _ _

@[simp] theorem number_rev (T : Net F) (D : Sight.Book Key) (a : Ray) :
    T.number D a.rev = T.number D a := by rw [number,id_rev,number]

@[simp] theorem ticket_rev (T : Net F) (D : Sight.Book Key) (a : Ray) :
    T.ticket D a.rev = -T.ticket D a := by rw [ticket,Ray.rev_snd,number_rev,Sight.opposite,ticket]

def Coded (T : Net F) (D : Sight.Book Key) :=
  ∀ a, T.ok a → D.hit (T.identifier a).key ∧ 0 < D.ix (T.identifier a).key

theorem Coded.decode (p : T.Coded D) (ha : T.ok a) :
    Sight.decode D (T.number D a) = T.identifier a := recoverIndex (p a ha).1

theorem Coded.range (p : T.Coded D) (ha : T.ok a) :
    16 ≤ T.number D a ∧ T.number D a < 16 * D.cells.size := by
  obtain ⟨u,v⟩ := p a ha
  have := (Book.found u).1
  have := (T.identifier a).small
  unfold number Sight.indexOf
  omega

theorem Coded.pos (p : T.Coded D) (ha : T.ok a) :
    0 < T.number D a := Nat.lt_of_lt_of_le (by decide) (p.range ha).1

theorem Coded.nonzero (p : T.Coded D) (ha : T.ok a) :
    T.ticket D a ≠ 0 := by
  have := p.pos ha
  intro e
  have q := ticket_abs T D a
  rw [e] at q;omega

theorem Coded.approved (p : T.Coded D) (t : T.Best) (ha : T.ok a) :
    (Sight.decode D (T.number D a)).pass := by rw [p.decode ha];exact unblocked ha t

end


end Net
end Crown.Frame
