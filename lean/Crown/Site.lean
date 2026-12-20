import Crown.Seam

/-! Midpoint frames and abstract vertex names on oriented polygons. -/
namespace Crown.Frame
open List Col
open Class12 (D Row Rows Paint par par_perm Integral Exact roll roll_perm
  Motion Rotates Rotations on_set injective_on map_extends nodup_cons_parts
  row_sub allperm par_point par_map par_xor par_agree)
variable {d : Job} {F : Frame d} {u : F.Names} {P Q : Rows} {r s : Row} {n : Int}

def nextCol (h : Bool) (c : Col) := if h then succ c else pred c

@[simp] theorem next_back (h : Bool) (c : Col) :
    nextCol (!h) (nextCol h c) = c := by cases h <;> simp [nextCol]
@[simp] theorem next_next (h : Bool) (c : Col) :
    nextCol h (nextCol h c) = nextCol (!h) c := by cases h <;> simp [nextCol]

def signed (b : Bool) (t : Int) := if b then t else -t
def load (d : Job) (b : Bool) (c : Col) (s : Ink) := signed b (entry d s c)

theorem load_way (d : Job) (b : Bool) (c : Col) (s : Ink) :
    load d b c s = -way d b c s := by cases b <;> simp [way,load,signed]

theorem load_three (F : Frame d) (h : Bool) (c : Col) (s : Ink) (g : F.G) :
    F.go (F.go (F.go g c (load d h c s)) (nextCol h c) (load d h (nextCol h c) s))
      (nextCol (!h) c) (load d h (nextCol (!h) c) s) = g := by
  cases h
  · exact go_back _ _ _ _
  · exact go_turn _ _ _ _

structure Site (F : Frame d) where
  u : F.Names
  tag : Ray -> Row

namespace Site
variable (S : Site F)
def col (a : Ray) := if a.2 then (S.u a.1).1 else succ (S.u a.1).1
def mid (a : Ray) := (S.u a.1).2

@[simp] theorem mid_rev (a : Ray) : S.mid a.rev = S.mid a := rfl
theorem col_rev (a : Ray) : S.col a.rev = nextCol a.2 (S.col a) := by
  obtain ⟨i,_|_⟩ := a
  · exact (pred_succ _).symm
  · rfl

structure Join (a b : Ray) (n : Int) : Prop where
  color : S.col a.rev = S.col b
  tag : S.tag a.rev = S.tag b
  frame : F.go (S.mid a) (S.col b) n = S.mid b

theorem join_rev {a b : Ray} {n : Int} (h : S.Join a b n) :
    S.Join b.rev a.rev (-n) := by
  refine ⟨by rw [Ray.rev_rev,h.color],by rw [Ray.rev_rev,h.tag],?_⟩
  rw [h.color,S.mid_rev,S.mid_rev]
  exact go_inv h.frame

theorem join_extend {a b c : Ray} {m n : Int} (p : S.Join a b m)
    (q : S.Join b.rev c n) : S.Join a c (m+n) := by
  have e := q.color
  rw [Ray.rev_rev] at e
  refine ⟨p.color.trans e,p.tag.trans (by simpa only [Ray.rev_rev] using q.tag),?_⟩
  rw [<-F.add,<-e,p.frame,e]
  exact q.frame
end Site

namespace Net
noncomputable def site (T : Net F) : Site F := ⟨T.u,T.home⟩
theorem site_col (T : Net F) (a : Ray) : T.site.col a = T.base a := rfl
theorem site_mid (T : Net F) (a : Ray) : T.site.mid a = T.center a := rfl
theorem site_tag (T : Net F) (a : Ray) : T.site.tag a = T.home a := rfl

theorem nextJoin {T : Net F} {a : Ray} (h : T.ok a) :
    T.site.Join (T.side a) a (load d a.2 (T.base a) (T.ink a)) := by
  refine ⟨?_,?_,?_⟩
  · rw [rev_side]; exact spin_base h
  · rw [rev_side]; exact spin_home h
  · rw [load_way]
    exact go_inv (true_step h)
end Net
end Crown.Frame
