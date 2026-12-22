module

public import RangeMode.Patches

@[expose] public section

/-! Realizing a high-entropy set of necessary answers by additive
frequencies. Each key contains the sums of corresponding digits, with
one extra bit in each digit so that no carry is lost. -/
namespace RangeMode.Patch

def width (E : List Nat) := E.sum
def period (E : List Nat) := 2^width E
def keys (E : List Nat) := 2^E.length * period E

theorem period_pos (E : List Nat) : 0 < period E := Nat.pow_pos (by decide)
theorem keys_pos (E : List Nat) : 0 < keys E :=
  Nat.mul_pos (Nat.pow_pos (by decide)) (period_pos E)
theorem step_period (e : Nat) (E : List Nat) : period (e::E) = 2^e * period E := by
  simp [period,width,Nat.pow_add]
theorem step_keys (e : Nat) (E : List Nat) : keys (e::E) = 2*(2^e)*keys E := by
  simp only [keys,step_period,List.length_cons,Nat.pow_succ]
  grind

def radix (e : Nat) := 2*2^e
theorem radix_pos (e : Nat) : 0 < radix e := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))

def target : List Nat → Nat → Nat → Nat
  | [], _, _ => 0
  | e::E, i, j =>
    i%2^e + rev e (j/period E) + radix e * target E (i/2^e) j

def decode : List Nat → Nat → Nat
  | [], _ => 0
  | e::E, z => z%radix e + 2^e * decode E (z/radix e)

theorem digit_lt (e i j : Nat) : i%2^e + rev e j < radix e := by
  have hl := Nat.mod_lt i (by exact Nat.pow_pos (by decide) : 0 < 2^e)
  have hr := rev_lt e j
  unfold radix; omega

theorem digits (e : Nat) (E : List Nat) (i j : Nat) :
    target (e::E) i j / radix e = target E (i/2^e) j ∧
    target (e::E) i j % radix e = i%2^e + rev e (j/period E) := by
  apply (Nat.div_mod_unique (radix_pos e)).mpr
  exact ⟨rfl,digit_lt _ _ _⟩

theorem target_lt (E : List Nat) (i j : Nat) : target E i j < keys E := by
  induction E generalizing i with
  | nil => exact keys_pos _
  | cons e E ih =>
    rw [step_keys,Nat.mul_comm (2*2^e),show 2*2^e = radix e from rfl,
      ← Nat.div_lt_iff_lt_mul (radix_pos e),(digits e E i j).1]
    exact ih _

theorem decode_target (E : List Nat) (i j : Nat) :
    decode E (target E i j) = value (width E) i j := by
  induction E generalizing i with
  | nil => simp [decode,value,width,rev,Nat.mod_one]
  | cons e E ih =>
    rw [decode,(digits e E i j).1,(digits e E i j).2,ih]
    simp only [value,period,show width (e::E) = e+width E by simp [width]]
    rw [Nat.pow_add,Nat.mod_mul,Nat.add_comm e (width E),rev_add]
    grind

def cap (e : Nat) := 4*(2^e)^2
def constantDigit (e z : Nat) := cap e - z^2
def varyingDigit (e a x z : Nat) := cap e*a + 2*x*z

theorem cap_eq (e : Nat) : cap e = (radix e)^2 := by unfold cap radix; grind

theorem square_gap (a b : Nat) :
    2*a*b ≤ a^2+b^2 ∧ (a^2+b^2 ≤ 2*a*b → a = b) := by
  have aux (x y : Nat) (h : x ≤ y) :
      2*x*y ≤ x^2+y^2 ∧ (x^2+y^2 ≤ 2*x*y → x = y) := by
    obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le h
    have e : 2*x*(x+z)+z^2 = x^2+(x+z)^2 := by grind
    constructor
    · omega
    · intro hh
      by_cases hz : z = 0
      · simp [hz]
      · have : 0 < z^2 := Nat.pow_pos (by omega)
        omega
  by_cases he : a ≤ b
  · exact aux _ _ he
  have hv := aux b a (by omega)
  rw [Nat.mul_right_comm 2, Nat.add_comm (b^2)] at hv
  exact ⟨hv.1,fun h => (hv.2 h).symm⟩

def digitScore (e a b x y z : Nat) :=
  constantDigit e z + varyingDigit e a x z + varyingDigit e b y z

theorem digit_best {e x y z : Nat} (a b : Nat) (hz : z < radix e) (ht : x+y < radix e) :
    digitScore e a b x y z ≤ digitScore e a b x y (x+y) ∧
    (digitScore e a b x y (x+y) ≤ digitScore e a b x y z → z = x+y) := by
  have eqn (k : Nat) (h : k < radix e) :
      digitScore e a b x y k + k^2 = cap e + cap e*a + cap e*b + 2*(x+y)*k := by
    have hl : k^2 ≤ cap e := by rw [cap_eq]; exact Nat.pow_le_pow_left (Nat.le_of_lt h) 2
    unfold digitScore constantDigit varyingDigit
    have hs := Nat.sub_add_cancel hl
    grind
  have he := eqn z hz
  have hv := eqn (x+y) ht
  rw [show 2*(x+y)*(x+y) = 2*(x+y)^2 by grind] at hv
  obtain ⟨hl,hr⟩ := square_gap (x+y) z
  constructor
  · omega
  · exact fun h => (hr (by omega)).symm

def core : List Nat → Nat → Nat
  | [], _ => 0
  | e::E, z => constantDigit e (z%radix e) + core E (z/radix e)

def lhs : List Nat → Nat → Nat → Nat
  | [], _, _ => 0
  | e::E, i, z => varyingDigit e i (i%2^e) (z%radix e) + lhs E (i/2^e) (z/radix e)

def rhs : List Nat → Nat → Nat → Nat
  | [], _, _ => 0
  | e::E, j, z => varyingDigit e (j/period E) (rev e (j/period E)) (z%radix e) +
      rhs E j (z/radix e)

def score (E : List Nat) (i j z : Nat) := lhs E i z + core E z + rhs E j z
theorem score_step (e : Nat) (E : List Nat) (i j z : Nat) :
    score (e::E) i j z =
      digitScore e i (j/period E) (i%2^e) (rev e (j/period E)) (z%radix e) +
      score E (i/2^e) j (z/radix e) := by
  simp only [score,core,lhs,rhs,digitScore]; omega

theorem score_best (E : List Nat) (i j z : Nat) (hz : z < keys E) :
    score E i j z ≤ score E i j (target E i j) ∧
    (score E i j (target E i j) ≤ score E i j z → z = target E i j) := by
  induction E generalizing i z with
  | nil =>
    have : z = 0 := by change z < 1 at hz; omega
    rw [this,target]; simp
  | cons e E ih =>
    rw [step_keys,Nat.mul_comm (2*2^e),show 2*2^e = radix e from rfl,
      ← Nat.div_lt_iff_lt_mul (radix_pos e)] at hz
    obtain ⟨hl,hr⟩ := ih (i/2^e) (z/radix e) hz
    obtain ⟨ha,hb⟩ := digit_best i (j/period E)
      (Nat.mod_lt z (radix_pos e)) (digit_lt e i (j/period E))
    rw [score_step,score_step,(digits e E i j).1,(digits e E i j).2]
    constructor
    · exact Nat.add_le_add ha hl
    · intro h
      have h1 := hb (by omega)
      have h2 := hr (by omega)
      have hv := Nat.mod_add_div z (radix e)
      rw [h1,h2] at hv; exact hv.symm

end RangeMode.Patch
