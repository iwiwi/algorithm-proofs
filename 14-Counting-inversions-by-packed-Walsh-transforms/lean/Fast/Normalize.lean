module

public import Fast.Index

@[expose] public section
namespace Fast.Arith
open Inv Inv.RAM

/-- Width of one of the sixteen inspected chunks. -/
def bits (a : Inv.Scale) := a.K+4
def B (a : Inv.Scale) := 2^bits a
def P (a : Inv.Scale) := 3*a.w
def F (a : Inv.Scale) := 2^P a
def wide (a : Inv.Scale) := 8*a.w
def cells (a : Inv.Scale) := 3*a.s

def lengthOf (x : ℕ) := if x=0 then 0 else x.log2+1
def guess (a : Inv.Scale) (i : ℕ) := B a * B a / (B a + i)
def limb (a : Inv.Scale) (x i : ℕ) := x / 2^(i*bits a) % B a
def offer (a : Inv.Scale) (x i : ℕ) :=
  lengthOf (limb a x i) + (if 0 < limb a x i then 1 else 0) * (i*bits a)

/-- Successive maxima, using saturating subtraction. -/
def scan (a : Inv.Scale) (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => offer a x i + (scan a x i - offer a x i)

variable {a : Inv.Scale} {x y i j b : ℕ}

theorem B_eq (a : Inv.Scale) : B a = a.s := by
  rw [B,bits,pow_add,Inv.Scale.s,Inv.Scale.N,mul_comm]
  rfl

theorem bp (a : Inv.Scale) : 0 < B a := Nat.pow_pos (by decide)
theorem wp (a : Inv.Scale) : 32 ≤ a.w := by have := a.pos; unfold Inv.Scale.w; omega
theorem kw (a : Inv.Scale) : bits a + 1 ≤ a.w := by unfold bits Inv.Scale.w; omega
theorem wb (a : Inv.Scale) : a.w ≤ 16*bits a := by unfold bits Inv.Scale.w; omega
theorem fp (a : Inv.Scale) : 0 < F a := Nat.pow_pos (by decide)

theorem len_zero : lengthOf 0 = 0 := by simp [lengthOf]
theorem len_pos (h : 0 < x) : lengthOf x=x.log2+1 := ite_eq_right (by omega)
theorem len_low (h : 0 < x) : 2^(lengthOf x-1) ≤ x := by
  rw [len_pos h,Nat.add_sub_cancel]; exact Nat.log2_self_le h.ne'

theorem len_high (x : ℕ) : x < 2^lengthOf x := by
  by_cases hx : x=0
  · subst x; exact Nat.pow_pos (by decide)
  rw [lengthOf,ite_eq_right hx]
  exact Nat.lt_log2_self

theorem len_le (h : x < 2^b) : lengthOf x ≤ b := by
  by_cases hx : x=0
  · rw [hx,len_zero]; omega
  have := Nat.pow_lt_pow_iff_right (by decide : 1 < (2:ℕ)) |>.mp
    ((Nat.log2_self_le hx).trans_lt h)
  rw [lengthOf,ite_eq_right hx]
  exact this

theorem len_step (x : ℕ) :
    lengthOf (x+1) = lengthOf x + (1-(if x+1 < 2^lengthOf x then 1 else 0)) := by
  have p := Nat.succ_pos x
  by_cases h : x+1 < 2^lengthOf x
  · rw [ite_eq_left h,len_pos p]
    have hx : x ≠ 0 := by intro e; subst x; simp [len_zero] at h
    have hn := Nat.log2_self_le hx
    rw [lengthOf,ite_eq_right hx] at h ⊢
    rw [(Nat.log2_eq_iff p.ne').mpr ⟨hn.trans (by omega),h⟩]
  have hh := len_high x
  have e : x+1=2^lengthOf x := by omega
  rw [ite_eq_right h,len_pos p,(Nat.log2_eq_iff p.ne').mpr
    (show 2^lengthOf x ≤ x+1 ∧ x+1 < 2^(lengthOf x+1) by rw [e,pow_succ]; omega)]

theorem len_quotient (h : 0 < x / 2^b) :
    lengthOf x = lengthOf (x / 2^b)+b := by
  have xp : 0 < x := h.trans_le (Nat.div_le_self _ _)
  have el := (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide : (0:ℕ)<2))).mp
    (len_low h)
  have eh := (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide : (0:ℕ)<2))).mp
    (len_high (x/2^b))
  rw [← pow_add] at el eh
  have hp : 0 < lengthOf (x/2^b) := by rw [len_pos h]; omega
  rw [len_pos xp,(Nat.log2_eq_iff xp.ne').mpr
    ⟨el,by rw [show lengthOf (x/2^b)-1+b+1 = lengthOf (x/2^b)+b by omega]; exact eh⟩]
  omega


theorem length_mono (h : x ≤ y) : lengthOf x ≤ lengthOf y := len_le (h.trans_lt (len_high _))

theorem offer_le (a : Inv.Scale) (x i : ℕ) : offer a x i ≤ lengthOf x := by
  by_cases h : 0 < limb a x i
  · have h1 : limb a x i ≤ x / 2^(i*bits a) := Nat.mod_le _ _
    rw [offer,ite_eq_left h,one_mul,len_quotient (h.trans_le h1)]
    exact Nat.add_le_add_right (length_mono h1) _
  have e : limb a x i=0 := by omega
  rw [offer,ite_eq_right h,e,len_zero,zero_mul,zero_add]
  omega

theorem scan_le (a : Inv.Scale) (x i : ℕ) : scan a x i ≤ lengthOf x := by
  induction i with
  | zero => rw [scan]; omega
  | succ i ih => rw [scan]; have := offer_le a x i; omega

theorem scan_of_lt (h : x < 2^(i*bits a)) : scan a x i = lengthOf x := by
  induction i with
  | zero =>
    simp at h
    rw [scan,h,len_zero]
  | succ i ih =>
    have hl : x / 2^(i*bits a) < B a := by
      rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide)),B,← pow_add]
      rw [add_mul,one_mul,add_comm (i*bits a)] at h
      exact h
    have e : limb a x i = x / 2^(i*bits a) := Nat.mod_eq_of_lt hl
    rw [scan,offer,e]
    have hs := scan_le a x i
    by_cases hp : 0 < x / 2^(i*bits a)
    · rw [ite_eq_left hp,one_mul,← len_quotient hp]; omega
    have eq : x / 2^(i*bits a)=0 := by omega
    have hx : x < 2^(i*bits a) := (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mp
      (show x / 2^(i*bits a) < 1 by omega) |>.trans_le (by rw [one_mul])
    rw [ite_eq_right hp,eq,len_zero,zero_mul,ih hx]; omega

theorem scan_exact (h : x < 2^a.w) : scan a x 16 = lengthOf x :=
  scan_of_lt (h.trans_le (Nat.pow_le_pow_right (by decide) (wb a)))

theorem guess_bound (a : Inv.Scale) (i : ℕ) : guess a i ≤ B a :=
  Nat.div_le_of_le_mul (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))

theorem guess_first (a : Inv.Scale) : guess a 0=B a := by
  rw [guess,add_zero,Nat.mul_div_cancel_left _ (bp a)]

theorem guess_step (a : Inv.Scale) (i : ℕ) :
    guess a (i+1) = guess a i -
      (if B a*B a < (B a+i+1)*guess a i then 1 else 0) := by
  let k := B a+i
  let c := B a*B a
  have hp : 0 < k := Nat.add_pos_left (bp _) i
  have hk : guess a i ≤ k := (guess_bound _ _).trans (Nat.le_add_right _ _)
  have ej : guess a (i+1)=c/(k+1) := by unfold guess k c; rw [add_assoc]
  have hl : k*guess a i ≤ c := Nat.mul_div_le _ _
  have hu : c < (guess a i+1)*k :=
    (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self _)
  rw [ej]
  apply Nat.div_eq_of_lt_le
  · change (guess a i - (if c < (k+1)*guess a i then 1 else 0))*(k+1) ≤ c
    split
    · by_cases h : guess a i=0
      · simp [h]
      rw [Nat.sub_mul,one_mul,mul_add,mul_one,mul_comm _ k]
      omega
    rw [Nat.sub_zero,mul_comm]
    omega
  change c < (guess a i - (if c < (k+1)*guess a i then 1 else 0) + 1)*(k+1)
  split
  · rename_i h
    exact h.trans_le (by rw [mul_comm]; exact Nat.mul_le_mul_right _ (by omega))
  exact hu.trans_le (Nat.mul_le_mul_left _ (by omega))
end Fast.Arith
