import Crown.Tiles
/-! Reading the whole circumference as a closed payment walk. -/
namespace Crown.Frame
open List Col
open Class12 (D Row Rows Paint par par_perm Integral Exact roll roll_perm
  Motion Rotates Rotations on_set injective_on map_extends nodup_cons_parts
  row_sub allperm par_point par_map par_xor par_agree)
variable {d : Job} {F : Frame d} {u : F.Names} {P Q : Rows} {r s : Row} {n : Int}

namespace One
open Net (hit)


def duration (l : List Arc) := (l.map Arc.len).sum
def height (l : List Arc) := (l.map Arc.step).sum
def outlay (B : Book) (l : List Arc) := (l.map (fun e => e.cash.pay B)).sum

def Travels (i : Nat) : List Arc -> Nat -> Prop
  | [],j => i=j
  | e::l,j => e.src=i ∧ Travels e.dst l j

theorem linked_append {l r : List Arc} {i j : Nat} :
    Travels i (l++r) j ↔ ∃ u, Travels i l u ∧ Travels u r j := by
  induction l generalizing i with
  | nil => simp [Travels]
  | cons e l ih =>
    simp only [cons_append,Travels,ih]
    grind

@[simp] theorem duration_append (l r : List Arc) : duration (l++r)=duration l+duration r :=
  by simp [duration]
@[simp] theorem height_append (l r : List Arc) : height (l++r)=height l+height r :=
  by simp [height]
@[simp] theorem outlay_append (B : Book) (l r : List Arc) : outlay B (l++r)=outlay B l+outlay B r :=
  by simp [outlay]
end One
end Crown.Frame
namespace Crown.Frame
open List Col
open Class12 (D Row Rows Paint par par_perm Integral Exact roll roll_perm
  Motion Rotates Rotations on_set injective_on map_extends nodup_cons_parts
  row_sub allperm par_point par_map par_xor par_agree)
variable {F : Frame .C1} {u : F.Names} {P Q : Rows} {r s : Row} {n : Int}

namespace Net
variable {T : Net F} {i j : D}
variable {a b c : Ray}

noncomputable section
open Classical

open Crown.Frame.One


variable {L : Bans} {B : Book} {l : List Arc}

def Journey (T : Net F) (L : Bans) (B : Book) (a : Ray) : List Arc -> Prop
  | [] => True
  | e::l => T.TileAt L B a e ∧ Journey T L B (T.ray a e.len) l

theorem itinerary (ha : T.ok a) (t : T.Best) (f : T.Avoids L) (p : T.startAt B a)
    {n : Nat} (q : T.startAt B (T.ray a n)) :
    ∃ l, T.Journey L B a l ∧ duration l=n := by
  induction n using Nat.strongRecOn generalizing a with
  | ind n ih =>
    by_cases x : n=0
    · exact ⟨[],trivial,x.symm⟩
    obtain ⟨e,k⟩ := tile_exists ha t f p
    have r := k.positive
    have h : e.len ≤ n := Nat.le_of_not_gt (fun v => k.inside n (by omega) v q)
    have g : T.ray (T.ray a e.len) (n-e.len) = T.ray a n := by
      rw [ray,ray,<-advance_add,Nat.add_sub_of_le h]
    obtain ⟨l,u,z⟩ := ih (n-e.len) (by omega) (ha.adv _) k.ends (by rw [g];exact q)
    exact ⟨e::l,⟨k,u⟩,by rw [duration,map_cons,sum_cons,<-duration,z,Nat.add_sub_of_le h]⟩

theorem circumference (ha : T.ok a) (t : T.Best) (f : T.Avoids L) (p : T.startAt B a) :
    ∃ l, T.Journey L B a l ∧ duration l=T.val a :=
  itinerary ha t f p (by rw [ha.read.2];exact p)

theorem subtotal_add (T : Net F) (a : Ray) (m n : Nat) (w : Ray -> Int) :
    T.subtotal a (m+n) w=T.subtotal a m w + T.subtotal (T.ray a m) n w := by
  rw [subtotal,walk_add,map_append,sum_append];rfl

theorem Journey.reading (k : T.Journey L B a l) :
    Travels (T.point a) l (T.point (T.ray a (duration l))) ∧
    height l=T.subtotal a (duration l) T.motion ∧
    outlay B l=T.subtotal a (duration l) (T.spend B) := by
  induction l generalizing a with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons e l ih =>
    rw [Journey] at k
    obtain ⟨p,q,w⟩ := ih k.2
    have g : duration (e::l)=e.len+duration l := by simp [duration]
    rw [g,ray,advance_add,Travels,subtotal_add,subtotal_add]
    exact ⟨⟨k.1.left,by rw [k.1.right];exact p⟩,by
       rw [height,map_cons,sum_cons,<-height,k.1.step,q],by
       rw [outlay,map_cons,sum_cons,<-outlay,k.1.cost,w]⟩

theorem Journey.complete (k : T.Journey L B a l) (ha : T.ok a) (d : duration l=T.val a) :
    Travels (T.point a) l (T.point a) ∧
    height l=((T.ring a).map T.motion).sum ∧
    outlay B l=((T.fan (T.home a)).map (T.spend B)).sum := by
  have w := k.reading
  rw [d,ha.read.2] at w
  rw [<-sum_eq (ha.read.1.map _)]
  exact w

theorem alternating (T : Net F) (n : Nat) (a : Ray) :
    ((walk T.spin a (2*n)).map (fun b => signed b.2 1)).sum=0 := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ,walk,walk,map_cons,map_cons,sum_cons,sum_cons,ih,spin_snd]
    cases a.2 <;> rfl

theorem motion_zero (ha : T.ok a) (v : T.val a≠4) (h : T.val a < 92) :
    ((T.ring a).map T.motion).sum = 0 := by
  have g := avg_balance ha v h
  rw [chain,map_map] at g
  unfold motion
  rw [sum_minus,show ((T.ring a).map (fun b => signed b.2 1)).sum=0 from
      alternating T (T.home a).length a,Int.sub_zero]
  refine Eq.trans (congrArg List.sum (map_congr_left ?_)) g
  intro b m
  obtain ⟨hb,k⟩ := on_ring ha m
  rw [same_origin hb ha k];rfl
end


end Net
end Crown.Frame
