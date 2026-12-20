import Crown.CensusTags
/-! Polygon boundaries. Each ray is read from its base toward its reverse. -/
namespace Crown.Frame
open List Col
open Class12 (D Row Rows Paint par par_perm Integral Exact roll roll_perm
  Motion Rotates Rotations on_set injective_on map_extends nodup_cons_parts
  row_sub allperm par_point par_map par_xor par_agree)
variable {d : Job} {F : Frame d} {u : F.Names} {P Q : Rows} {r s : Row} {n : Int}

abbrev Loop := List Ray
abbrev Loops := List Loop
namespace Loop
variable {α : Type} {a b c : Ray} {L M N : Loop} {K J : Loops}
variable {X V : Paint} {f : Ray -> α} {v w : α}

def back (L : Loop) : Loop := L.reverse.map Ray.rev
def edges (L : Loop) : Row := L.map Prod.fst

@[simp] theorem back_nil : back [] = [] := rfl
@[simp] theorem back_cons (a : Ray) (L : Loop) : back (a::L) = back L ++ [a.rev] := by
  simp [back]
@[simp] theorem back_app (L M : Loop) : back (L++M) = back M ++ back L := by
  simp [back]
@[simp] theorem back_back (L : Loop) : back (back L) = L := by
  induction L <;> simp_all
@[simp] theorem in_back : a ∈ back L ↔ a.rev ∈ L := by
  simp only [back,mem_map,mem_reverse]
  constructor
  · rintro ⟨a,h,rfl⟩;simpa
  · exact fun h => ⟨_,h,Ray.rev_rev a⟩

@[simp] theorem edges_nil : edges [] = [] := rfl
@[simp] theorem edges_cons (a : Ray) (L : Loop) : edges (a::L) = a.1 :: edges L := rfl
@[simp] theorem edges_app (L M : Loop) : edges (L++M) = edges L ++ edges M :=
  map_append
@[simp] theorem edges_back (L : Loop) : edges (back L) = (edges L).reverse := by
  induction L <;> simp_all

def Path (f : Ray -> α) (s : α) : Loop -> α -> Prop
  | [],t => s=t
  | a::l,t => s=f a ∧ Path f (f a.rev) l t

def Closed (f : Ray -> α) (L : Loop) := ∃ s, Path f s L s

@[simp] theorem path_nil : Path f v [] w ↔ v=w := Iff.rfl
@[simp] theorem path_cons : Path f v (a::L) w ↔ v=f a ∧ Path f (f a.rev) L w := Iff.rfl
@[simp] theorem start : Closed f (a::L) ↔ Path f (f a.rev) L (f a) := by
  simp [Closed]

theorem path_app : Path f v (L++M) w ↔ ∃ z, Path f v L z ∧ Path f z M w := by
  induction L generalizing v with
  | nil => simp
  | cons a L ih =>
    rw [cons_append,path_cons,ih]
    constructor
    · rintro ⟨m,t,p,q⟩; exact ⟨t,⟨m,p⟩,q⟩
    · rintro ⟨t,⟨m,p⟩,q⟩; exact ⟨m,t,p,q⟩

theorem path_back : Path f v (back L) w ↔ Path f w L v := by
  induction L generalizing w v with
  | nil => simp [eq_comm]
  | cons a L ih =>
    rw [back_cons,path_app]
    simp only [ih,path_cons,path_nil,Ray.rev_rev]
    constructor
    · rintro ⟨_,p,rfl,rfl⟩; exact ⟨rfl,p⟩
    · rintro ⟨rfl,p⟩; exact ⟨_,p,rfl,rfl⟩

theorem closed_app : Closed f (L++M) ↔ ∃ v w, Path f v L w ∧ Path f w M v := by
  simp only [Closed,path_app]

theorem rotate : Closed f (L++M) ↔ Closed f (M++L) := by
  simp only [closed_app]
  constructor <;> rintro ⟨v,w,k,h⟩ <;> exact ⟨w,v,h,k⟩

theorem path_unique {t : α} (a : Path f v L w) (b : Path f v L t) : w=t := by
  induction L generalizing v with
  | nil => exact Eq.trans (Eq.symm a) b
  | cons _ _ ih => exact ih a.2 b.2

theorem ends {p q : α} (e : L ≠ []) (h : Path f v L w) (g : Path f p L q) :
    v=p ∧ w=q := by
  obtain ⟨a,l,rfl⟩ := exists_cons_of_ne_nil e
  exact ⟨h.1.trans g.1.symm,path_unique h.2 g.2⟩

theorem closed_merge (m : M ≠ []) (h : Closed f (L++back M))
    (g : Closed f (M++N)) : Closed f (L++N) := by
  obtain ⟨u,v,s,k⟩ := closed_app.mp h
  obtain ⟨w,t,l,q⟩ := closed_app.mp g
  obtain ⟨rfl,rfl⟩ := ends m (path_back.mp k) l
  exact closed_app.mpr ⟨_,_,s,q⟩

theorem agree {g : Ray -> α} (h : ∀ i ∈ edges L, ∀ a : Ray, a.1=i -> f a = g a) :
    Path f v L w ↔ Path g v L w := by
  induction L generalizing v with
  | nil => rfl
  | cons a L ih =>
    rw [edges_cons,forall_mem_cons] at h
    rw [path_cons,path_cons,h.1 a rfl,ih h.2,h.1 a.rev rfl]

theorem agree_closed {g : Ray -> α} (h : ∀ i ∈ edges L, ∀ a : Ray, a.1=i -> f a = g a) :
    Closed f L ↔ Closed g L := by simp only [Closed,agree h]


end Loop
end Crown.Frame
