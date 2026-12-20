import Crown.Surface

/-! Geometry at a triangle and the Euler lower bound. -/
namespace Crown.Frame
open List Col
open Class12 (D Row Rows Paint par par_perm Integral Exact roll roll_perm
  Motion Rotates Rotations on_set injective_on map_extends nodup_cons_parts
  row_sub allperm par_point par_map par_xor par_agree)
variable {d : Job} {F : Frame d} {u : F.Names} {P Q : Rows} {r s : Row} {n : Int}

theorem Face.raw (h : F.Face u r) :
    ∃ a b c g t, r = [a,b,c] ∧ u a = (x,g) ∧ u b = (y,F.go g y (entry d t y)) ∧
      u c = (z,F.go (F.go g y (entry d t y)) z (entry d t z)) ∧ r.map u = F.face g t := by
  obtain ⟨g,t,hw⟩ := h
  obtain _|⟨a,_|⟨b,_|⟨c,w⟩⟩⟩ := r <;> simp [face] at hw
  obtain ⟨h1,h2,h3,rfl⟩ := hw
  exact ⟨a,b,c,g,t,rfl,h1,h2,h3,by simp [h1,h2,h3,face]⟩

theorem Face.len (h : F.Face u r) : r.length = 3 := by
  obtain ⟨a,b,c,_,_,rfl,_⟩ := h.raw
  rfl

theorem Face.distinct (h : F.Face u r) : (r.map u).Nodup := by
  obtain ⟨_,_,_,w,t,_,_,_,_,h⟩ := h.raw
  simp [h,face]

theorem go_cancel {g h : F.G} {i : Col} {a : Int} (e : F.go g i a = F.go h i a) :
    g = h := by
  have z := congrArg (fun k => F.go k i (-a)) e
  simpa only [F.add, Int.add_right_neg, F.zero] using z

theorem Face.same (hf : F.Separated) (a : F.Face u r) (b : F.Face u s)
    {i} (hr : i ∈ r) (hs : i ∈ s) (eq : F.label (r.map u) = F.label (s.map u)) :
    r.map u = s.map u := by
  obtain ⟨g,t,er⟩ := a
  obtain ⟨h,l,es⟩ := b
  rw [er,es,label_face hf,label_face hf] at eq
  cases eq
  have f : u i ∈ F.face g t := er ▸ mem_map_of_mem hr
  have k : u i ∈ F.face h t := es ▸ mem_map_of_mem hs
  rw [er,es]
  suffices g=h by rw [this]
  simp only [face,mem_cons, not_mem_nil,or_false] at f k
  rcases f with f|f|f <;> rw [f] at k <;> simp at k
  · exact k
  · exact go_cancel k
  · exact go_cancel (go_cancel k)

theorem size (h : ∀ r ∈ P, F.Face u r) : P.flatten.length = 3*P.length := by
  induction P with
  | nil => rfl
  | cons a P ih =>
    rw [forall_mem_cons] at h
    rw [flatten_cons,length_append,h.1.len,ih h.2,length_cons]
    omega

theorem MapPair.euler (M : F.MapPair u P Q n) (h : n ≠ 0) (R : Rotations P Q) :
    R.Z.flatten.length + 1 <= P.length + Q.length + R.Z.length := by
  have t : Q ≠ [] := by
    intro e
    subst Q
    have f := (size M.pos).symm.trans M.pair.length_eq
    simp at f
    have b := M.value
    rw [show P=[] from length_eq_zero_iff.mp (by omega)] at b
    exact h (by simpa [bill] using b.symm)
  obtain ⟨a,w,rfl⟩ := exists_cons_of_ne_nil t
  have l := Class12.euler R M.plan (show a ≠ [] by
    have p := (M.neg a (by simp)).len
    intro e
    simp [e] at p)
  rw [R.vertices.length_eq,length_cons]
  omega

def deg (r : Row) := 2*r.length

theorem totalDegree (P : Rows) : (P.map deg).sum = 2*P.flatten.length := by
  induction P with
  | nil => rfl
  | cons r P ih =>
    rw [map_cons,sum_cons,ih,flatten_cons,length_append]
    unfold deg
    omega

theorem MapPair.curvature (M : F.MapPair u P Q n) (h : n ≠ 0) (R : Rotations P Q) :
    (R.Z.map deg).sum + 6 <= 6*R.Z.length := by
  have e := M.euler h R
  rw [totalDegree]
  have l := R.vertices.length_eq
  have k := M.pair.length_eq
  have p := size M.pos
  have q := size M.neg
  omega
end Crown.Frame
