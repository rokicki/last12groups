import Crown.Chunks
/-! The finite list alphabet at an edge. -/
namespace Crown
open List Col

def inks : List Ink := [.o,.i,.j,.k]
def colors : List Col := [.x,.y,.z]
def signs : List Bool := [false,true]

@[simp] theorem in_inks (s : Ink) : s ∈ inks := by cases s <;> decide
@[simp] theorem in_colors (c : Col) : c ∈ colors := by cases c <;> decide
@[simp] theorem in_signs (b : Bool) : b ∈ signs := by cases b <;> decide

def doubles (i : Col) : List Tone :=
  inks.map (fun a => twin a a) ++ match i with
  | x => [twin .o .i,twin .j .k]
  | y => [twin .o .j,twin .i .k]
  | z => [twin .o .k,twin .i .j]

def singles : List Tone := inks.map Tone.one
def palette (i : Col) := singles ++ doubles i

@[simp] theorem in_singles (s : Ink) : Tone.one s ∈ singles := mem_map_of_mem (in_inks s)
@[simp] theorem in_double (s : Ink) (i : Col) : twin s s ∈ doubles i :=
  mem_append_left _ (mem_map_of_mem (in_inks s))
@[simp] theorem in_alternate (s : Ink) (i : Col) : twin s (mate i s) ∈ doubles i := by
  cases i <;> cases s <;> decide

def Tone.flip (t : Tone) (i : Col) := twin (mate i t.first) (mate i t.last)

theorem flip_twin (a b : Ink) (i : Col) :
    (twin a b).flip i = twin (mate i a) (mate i b) := by
  cases a <;> cases b <;> cases i <;> rfl

def apart (u v : Tone) : Bool :=
  !(v.has u.first) && !(v.has u.last)

theorem first_has (t : Tone) : t.has t.first := by simp [Tone.has]
theorem last_has (t : Tone) : t.has t.last := by simp [Tone.has]

theorem apart_iff (u v : Tone) :
    apart u v ↔ ∀ s, u.has s -> v.has s -> False := by
  simp only [apart,Bool.and_eq_true,Bool.not_eq_eq_eq_not,Bool.not_true]
  constructor
  · rintro ⟨l,r⟩ s g h
    simp only [Tone.has,Bool.or_eq_true,beq_iff_eq] at g
    rcases g with rfl|rfl <;> simp_all
  · intro h
    exact ⟨Bool.eq_false_iff.mpr (h _ (first_has u)),Bool.eq_false_iff.mpr (h _ (last_has u))⟩

theorem apart_swap (u v : Tone) : apart u v=apart v u := by
  apply Bool.eq_iff_iff.mpr
  rw [apart_iff,apart_iff]; exact ⟨fun h s b a => h s a b,fun h s b a => h s a b⟩
end Crown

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

theorem double_at (ha : T.ok a) (t : T.Touch a r) (v : deg r=4) :
    T.offer a ∈ doubles (T.col r) := by
  rw [offer_at ha t v,withFour]
  split <;> simp

theorem palette_at (ha : T.ok a) (p : T.free a) :
    T.offer a ∈ palette (T.base (T.side a)) := by
  by_cases v : T.val (T.side a)=4
  · apply mem_append_right
    rw [<-home_color ha.side]
    exact double_at ha (Or.inr (Or.inl rfl)) v
  rw [offer_plain ⟨p,v⟩]
  exact mem_append_left _ (in_singles _)

theorem palette_far (g : T.Triple a b c) (p : T.free a) :
    T.offer a.rev ∈ palette (T.base c) := by
  rw [<-g.other]
  exact palette_at g.first.rev p.rev

theorem free_apart (ha : T.ok a) (p : T.free a) : apart (T.offer a) (T.offer a.rev) :=
  (apart_iff _ _).mpr (offer_distinct ha p)
end


end Net
end Crown.Frame
