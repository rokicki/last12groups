import Crown.Census
/-! Explicit maps for all five literal census rows in these two classes. -/
namespace Crown.Census
open Class2 Grp Job
variable {G : Type} [Grp G]

def pair (a b : G) : L false -> G
  | .a => a
  | .b => b
  | .A => ~a
  | .B => ~b

def triple (a b c : G) : L true -> G
  | .a => a
  | .b => b
  | .c => c
  | .A => ~a
  | .B => ~b
  | .C => ~c

theorem bar_pair (a b : G) (e) : pair a b (bar e) = ~(pair a b e) := by
  cases e <;> simp [pair,bar,inv_inv]
theorem bar_triple (a b c : G) (e) : triple a b c (bar e) = ~(triple a b c e) := by
  cases e <;> simp [triple,bar,inv_inv]

theorem cycle {a b : G} (h : a*b=1) : b*a=1 := by
  rw [eq_inv h,mul_inv]

theorem map1 (F : Frame C1) : Model row2882 (pair F.shift (F.along 1)) := by
  refine ⟨bar_pair _ _,?_⟩
  intro w hw
  simp only [row2882,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl
  · simpa only [read,pair,pow_succ,pow_zero] using F.shift_cube
  · have p := F.shift_word
    rw [show first C1=1 from rfl,show last C1= -2 from rfl,
      show F.along 3 = F.along 1 ^ 3 by rw [F.al_pow];rfl,
      show F.along (-2) = (~(F.along 1))^2 by rw [F.al_inv,F.al_pow];rfl] at p
    simpa only [read,pair,pow_succ,pow_zero,mul_one,assoc] using p

def main (a b : G) := a * b * a * ~b * ~b * a * ~b * ~b * ~b

theorem law5 (F : Frame C5) : main F.shift (F.along (-1)) = 1 := by
  let a := F.shift
  let b := F.along (-1)
  have p := F.shift_word
  have t : (a * ~b * ~b * a * ~b * ~b * ~b) * (a*b) = 1 := by
    unfold a b
    rw [F.al_inv,show (- -1:Int)=1 by decide]
    rw [show first C5=2 from rfl,show last C5= -1 from rfl,
      show F.along 3 = F.along 1 ^ 3 by rw [F.al_pow];rfl,
      show F.along 2 = F.along 1 ^ 2 by rw [F.al_pow];rfl] at p
    simpa only [pow_succ,pow_zero,mul_one,assoc] using p
  change main a b = 1
  simpa only [main,assoc] using cycle t

theorem map5 {a b : G} (p : a^3=1) (q : main a b=1) : Model row2895 (pair a b) := by
  refine ⟨bar_pair _ _,?_⟩
  intro w hw
  simp only [row2895,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl
  · simpa only [read,pair,pow_succ,pow_zero] using p
  · simpa only [read,pair,main,mul_one,assoc] using q

theorem map34884 {a b : G} (p : a^3=1) (q : main a b=1) :
    Model row34884 (triple (~a) b (~(~a*b*b))) := by
  refine ⟨bar_triple _ _ _,?_⟩
  intro w hw
  simp only [row34884,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl
  · simpa only [read,triple,pow_succ,pow_zero] using power_rev p
  · simp only [read,triple]; word
  · have h : (~(a*b*a)) * (~(~b*~b*a*~b*~b*~b)) = 1 := by
      rw [<- inv_product,cycle (a:=a*b*a) (by simpa only [main,assoc] using q),inv_one]
    simp only [read,triple,inv_inv,mul_one,assoc]
    simpa only [inv_product,inv_inv,assoc] using h

theorem map34888 {a b : G} (p : a^3=1) (q : main a b=1) :
    Model row34888 (triple a (~b) (~(a*~b*~b))) := by
  refine ⟨bar_triple _ _ _,?_⟩
  intro w hw
  simp only [row34888,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl
  · simpa only [read,triple,pow_succ,pow_zero] using p
  · simp only [read,triple]; word
  · simpa only [main,read,triple,inv_inv,mul_one,assoc] using q

def alt (a b : G) := ~b * ~b * a

theorem map27490 {a b : G} (p : a^3=1) (q : main a b=1) :
    Model row27490 (triple (alt a b * alt a b) (~(alt a b)) (~b)) := by
  let t := alt a b
  let k := ~b * t
  have e : b*b*t = a := by unfold t alt; word
  have r : (b*b*b)*(t*t*k) = 1 := by
    have h := congrArg (fun z => (~b*~b) * z * (b*b)) q
    unfold main at h
    rw [<- e] at h
    have m : t * (b*b*b*t*t*~b) = 1 := by
      simpa only [assoc,inv_act,act_inv,inv_mul,mul_inv,mul_one,one_mul] using h
    simpa only [k,assoc] using cycle m
  have cub : (t*t)^3 = 1 := by
    have g : a = ~k @> (~(t*t)) := by
      have f := eq_inv r
      calc
        a = (b*b*b)*k := by rw [<- e]; unfold k; word
        _ = _ := by rw [f]; word
    rw [g] at p
    have h := pow_of_conj k p
    rw [act_back] at h
    simpa only [inv_inv] using power_rev h
  refine ⟨bar_triple _ _ _,?_⟩
  intro w hw
  simp only [row27490,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl
  · simpa only [read,triple,pow_succ,pow_zero] using cub
  · simp only [read,triple]; word
  · simpa only [read,triple,inv_inv,mul_one,k,t,assoc] using cycle r

end Crown.Census
