import Class12.Bound

/-!
An explicit right action of the census generators. The first coordinate
is the running offset modulo 24, the second a positive word modulo common
expansion. Reading a word acts from left to right.
-/
namespace Class12
open List

abbrev State := L × Quotient words
def origin : State := (0,Quotient.mk words [])

def push (i : L) : Quotient words → Quotient words :=
  Quotient.lift (fun w => Quotient.mk words (w ++ [i])) (by
    intro u v h
    exact Quotient.sound (Join.append h [i]))

def a (z : State) : State := (inc z.1 16,z.2)
def b (z : State) : State := (inc z.1 4,z.2)
def c (z : State) : State := (inc z.1 1,push z.1 z.2)

def OneToOne {S : Type} (f : S → S) : Prop := ∀ ⦃x y⦄, f x = f y → x = y
def Bijection {S : Type} (f : S → S) : Prop := OneToOne f ∧ ∀ y, ∃ x, f x = y

theorem aaa (z : State) : a (a (a z)) = z := by
  obtain ⟨i,u⟩ := z
  exact Prod.ext ((by decide : ∀ i : L, inc (inc (inc i 16) 16) 16 = i) i) rfl

theorem abb (z : State) : b (b (a z)) = z := by
  obtain ⟨i,u⟩ := z
  exact Prod.ext ((by decide : ∀ i : L, inc (inc (inc i 16) 4) 4 = i) i) rfl

theorem a_bij : Bijection a := by
  constructor
  · intro x y he
    rw [← aaa x,he,aaa]
  · exact fun z => ⟨a (a z),aaa z⟩

theorem b_bij : Bijection b := by
  constructor
  · have bba (z : State) : a (b (b z)) = z := by
      obtain ⟨i,u⟩ := z
      exact Prod.ext ((by decide : ∀ i : L, inc (inc (inc i 4) 4) 16 = i) i) rfl
    intro x y he
    rw [← bba x,he,bba]
  · exact fun z => ⟨b (a z),abb z⟩

theorem square_push (i : L) (u : Quotient words) :
    push (inc i 19) (push (inc i 2) (push (inc i 1) (push i u))) = u := by
  induction u using Quotient.inductionOn with
  | _ w =>
    symm
    apply Quotient.sound
    have ins : Step w (w ++ rel i) := ⟨w,[],i,by simp,by simp⟩
    have h : Join w (w ++ rel i) := ⟨_,Exp.refl.more ins,Exp.refl⟩
    change Join w ((((w ++ [i]) ++ [inc i 1]) ++ [inc i 2]) ++ [inc i 19])
    simpa [rel] using h

theorem cccacb (z : State) : b (c (a (c (c (c z))))) = z := by
  obtain ⟨i,u⟩ := z
  have d : ∀ i : L, inc (inc i 1) 1 = inc i 2 ∧
      inc (inc (inc i 2) 1) 16 = inc i 19 ∧ inc (inc (inc i 19) 1) 4 = i := by decide
  obtain ⟨x,y,t⟩ := d i
  dsimp only [a,b,c]
  rw [x,y,t,square_push]

theorem c_bij : Bijection c := by
  constructor
  · intro x y eq
    rw [← cccacb x,eq,cccacb]
  · intro z
    exact ⟨a (c (c (c (b z)))), b_bij.1 (cccacb (b z))⟩

theorem acbccc (z : State) : c (c (c (b (c (a z))))) = z :=
  a_bij.1 (c_bij.1 (b_bij.1 (cccacb (b (c (a z))))))

def power {S : Type} (f : S → S) : Nat → S → S
  | 0, z => z
  | n+1, z => f (power f n z)

theorem power_add {S : Type} (f : S → S) (p q : Nat) (z : S) :
    power f (p+q) z = power f q (power f p z) := by
  induction q with
  | zero => rfl
  | succ q ih => rw [← Nat.add_assoc, power,ih,power]

theorem power_inj {S : Type} {f : S → S} (h : OneToOne f) (n : Nat) :
    OneToOne (power f n) := by
  induction n with
  | zero => exact fun _ _ eq => eq
  | succ n ih => exact fun _ _ eq => ih (h eq)

theorem inc_add (i : L) (n k : Nat) : inc (inc i n) k = inc i (n + k) := by
  apply Fin.ext
  simp only [inc,Nat.mod_add_mod,Nat.add_assoc]

theorem word_succ (q n : Nat) :
    word q (n+1) = word q n ++ [inc 0 (n * (1+4*q))] := by
  simp [word,range_succ]

theorem word_rotate (q n : Nat) (he : inc 0 ((n+1)*(1+4*q)) = 0) :
    roll (word q (n+1)) = (word q (n+1)).map (fun i => inc i (1+4*q)) := by
  have front : word q (n+1) = 0 :: (word q n).map (fun i => inc i (1+4*q)) := by
    unfold word
    rw [range_succ_eq_map,map_cons,map_map,map_map]
    simp only [Function.comp_def,Nat.zero_mul,Nat.succ_mul,inc_add]
    rfl
  conv => lhs; rw [front,roll]
  rw [word_succ,map_append,map_cons,map_nil,inc_add,← Nat.succ_mul,he]

def move (q : Nat) (z : State) := power b q (c z)

theorem b_power (q : Nat) (i : L) (u : Quotient words) :
    power b q (i,u) = (inc i (4*q),u) := by
  induction q with
  | zero =>
    have h : inc i 0 = i := by apply Fin.ext; simp [inc,Nat.mod_eq_of_lt i.isLt]
    simp [power,h]
  | succ q ih =>
    rw [power,ih]
    dsimp only [b]
    rw [inc_add,Nat.mul_succ]

theorem walk (q n : Nat) :
    power (move q) n origin = (inc 0 (n*(1+4*q)),Quotient.mk words (word q n)) := by
  induction n with
  | zero => rw [Nat.zero_mul]; rfl
  | succ n ih =>
    rw [power,ih,word_succ,Nat.succ_mul n (1+4*q)]
    dsimp only [move,c]
    rw [b_power,inc_add,inc_add]
    rfl

theorem moves_origin (m : Bool) (n : Nat) (hn : n > 0) :
    power (move (exponent m)) n origin ≠ origin := by
  intro eq
  rw [walk] at eq
  have offset := congrArg Prod.fst eq
  have word_eq := congrArg Prod.snd eq.symm
  have j : Join [] (word (exponent m) n) := Quotient.exact word_eq
  apply nontrivial (m := m) _ j
  refine ⟨?_,?_⟩
  · simp [word]; omega
  · cases n with
    | zero => omega
    | succ n => exact word_rotate _ _ offset


theorem move_injective (q : Nat) : OneToOne (move q) :=
  fun _ _ h => c_bij.1 (power_inj b_bij.1 q h)

theorem orbit_lt (m : Bool) {p q : Nat} (h : p < q) :
    power (move (exponent m)) p origin ≠ power (move (exponent m)) q origin := by
  intro eq
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt h)
  rw [Nat.add_comm,power_add] at eq
  exact moves_origin m k (by omega) (power_inj (move_injective _) p eq.symm)

theorem orbit_injective (m : Bool) (p q : Nat)
    (eq : power (move (exponent m)) p origin = power (move (exponent m)) q origin) : p = q := by
  apply Classical.byContradiction
  intro h
  exact (Nat.lt_or_gt_of_ne h).elim (fun g => orbit_lt m g eq) (fun g => orbit_lt m g eq.symm)

/-- The two witnesses have pairwise distinct nonnegative powers on one point. -/
theorem infinite :
    ∃ (S : Type) (a b c : S → S) (o : S),
    Bijection a ∧ Bijection b ∧ Bijection c ∧
    (∀ z, a (a (a z)) = z) ∧
    (∀ z, b (b (a z)) = z) ∧
    (∀ z, c (c (c (b (c (a z))))) = z) ∧
    (∀ p q : Nat, power (fun z => b (b (c z))) p o =
                    power (fun z => b (b (c z))) q o → p = q) ∧
    (∀ p q : Nat, power (fun z => b (b (b (c z)))) p o =
                    power (fun z => b (b (b (c z)))) q o → p = q) :=
  ⟨State,a,b,c,origin,a_bij,b_bij,c_bij,aaa,abb,acbccc,
    orbit_injective false,orbit_injective true⟩

end Class12
