module

public import Fast.Budgets

@[expose] public section
namespace Fast.Scale

/-- Scales for the label and mask families. -/
def base (b : ℕ) := 2^b
def unit (b : ℕ) := 2^(b*b)
def letters (b : ℕ) := base b ^ 8
def axes (b : ℕ) := unit b ^ 2 + 1
def aux (b : ℕ) := b * letters b
def copies (b : ℕ) := 4 * unit b ^ 4
def reserve (b : ℕ) := 12*b*b + 2
def logMasks (b : ℕ) := 4*b*b + 6
def logPairs (b : ℕ) := 16*b*b + 1
def groups (b : ℕ) := 2^b * ((2^(2*b)+1)*logPairs b)
def step (b c : ℕ) := unit b ^ 12 + unit b * base b ^ 15 * (c+2)

variable {b c : ℕ}

theorem unit_eq (b : ℕ) : unit b = (base b)^b := pow_mul _ _ _

theorem bp (b : ℕ) : b < base b := Nat.lt_two_pow_self

theorem b2 (h : 0 < b) : 2 ≤ base b := by
  simpa only [base,pow_one] using Nat.pow_le_pow_right (by decide : 0 < 2) h

theorem bu (h : 0 < b) : base b ≤ unit b :=
  Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right _ h)

theorem u2 (h : 0 < b) : 2 ≤ unit b := (b2 h).trans (bu h)

theorem axes_small (h : 0 < b) : Dom (unit b) (axes b) 3 :=
  ((Dom.var (u2 h)).pow 2).plus (Dom.one (u2 h))

theorem aux_small (h : 0 < b) : Dom (base b) (aux b) 10 :=
  ((((Dom.var (b2 h)).less (bp b).le).times ((Dom.var (b2 h)).pow 8))).more (by decide)

theorem quadratic (h : 31 ≤ b) : 32*b*b+2 ≤ base b := by
  unfold base
  induction b,h using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ]
    nlinarith

theorem aux_fit (h : 0 < b) : aux b + 1 ≤ base b ^ 9 := by
  have hu : 1 ≤ base b ^ 8 := Nat.pow_pos (by have := b2 h; omega)
  have ht := Nat.mul_le_mul_right (base b^8) (bp b)
  rw [Nat.succ_mul] at ht
  rw [show 9=8+1 by decide,pow_succ,Nat.mul_comm,aux,letters]
  omega

theorem groups_small (h : 31 ≤ b) : groups b ≤ base b^4 := by
  have hs : 2 * logPairs b ≤ base b := by
    unfold logPairs
    linarith [quadratic h]
  have he : 2^(2*b)+1 ≤ base b^2 * 2 := by
    rw [base,← pow_mul,Nat.mul_comm b 2]
    have := Nat.pow_pos (by decide : 2 > 0) (n:=2*b)
    omega
  apply (Nat.mul_le_mul_left (2^b) (Nat.mul_le_mul_right (logPairs b) he)).trans
  rw [Nat.mul_assoc (base b^2)]
  apply (Nat.mul_le_mul_left (2^b) (Nat.mul_le_mul_left (base b^2) hs)).trans
  change base b * _ ≤ _
  exact le_of_eq (by ring)

theorem window_small (h : 31 ≤ b) :
    2*unit b*logMasks b ≤ unit b*base b := by
  rw [Nat.mul_comm 2,Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  unfold logMasks
  nlinarith [quadratic h]

theorem labels (b : ℕ) : letters b ^ b = unit b ^ 8 := by
  rw [letters,unit_eq,← pow_mul,← pow_mul,Nat.mul_comm]

theorem rank (h : 0 < b) : axes b * (aux b + 1)^(b/2) ≤ letters b ^ b := by
  have h1 : aux b + 1 ≤ base b ^ 10 := by
    have e := Dom.var (b2 h)
    exact (((e.less (bp b).le).times (e.pow 8)).plus (Dom.one (b2 h))).le
  have h2 : (aux b+1)^(b/2) ≤ unit b^5 := by
    rw [unit_eq,← pow_mul]
    apply (Nat.pow_le_pow_left h1 (b/2)).trans
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by have := b2 h; omega) (by omega)
  rw [labels,show 8=3+5 by decide,pow_add]
  exact Nat.mul_le_mul (axes_small h).le h2

theorem square (h : 0 < b) : axes b * axes b ≤ copies b := by
  have h1 : axes b ≤ 2*unit b^2 := by
    have := Nat.pow_pos (n:=2) (show unit b > 0 by have := u2 h; omega)
    unfold axes; omega
  apply (Nat.mul_le_mul h1 h1).trans
  exact le_of_eq (by unfold copies; ring)

theorem budget (h : 31 ≤ b) :
    localCost (copies b) (axes b) (letters b^b) ((aux b+1)^(b/2)) (groups b)
      (aux b) (2*unit b*logMasks b) c ≤ copies b * letters b^b * step b c := by
  have hb : 0 < b := by omega
  have e : 1024 ≤ base b := Nat.le_trans (by decide : 1024 ≤ 2^31)
    (Nat.pow_le_pow_right (by decide) h)
  have hu : base b^6 ≤ unit b := by
    rw [unit_eq]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have hm : axes b ≤ 2 * unit b^2 := by
    have := Nat.pow_pos (n:=2) (show unit b > 0 by have := u2 hb; omega)
    unfold axes; omega
  have ht : 0 < groups b := by unfold groups logPairs; positivity
  have hg : 0 < 2*unit b*logMasks b := by unfold unit logMasks; positivity
  exact local_budget e hu (by unfold axes; omega) hm (labels b) (aux_fit hb)
    ht (groups_small h) hg (window_small h) (rank hb) (square hb)

theorem pair_count (b : ℕ) : letters b^b * letters b^b < 2^logPairs b := by
  rw [labels,unit,← pow_mul,← pow_add]
  exact Nat.pow_lt_pow_right (by decide) (by unfold logPairs; nlinarith)

theorem copy_bits (b : ℕ) : copies b * letters b^b = 2^reserve b := by
  rw [labels,copies,unit,← pow_mul,← pow_mul,show 4=2^2 by decide,← pow_add,← pow_add]
  congr 1
  unfold reserve
  ring

theorem mask_count (b : ℕ) : 16*copies b ≤ 2^logMasks b := by
  rw [copies,unit,← pow_mul,← Nat.mul_assoc,show 16*4=2^6 by decide,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by unfold logMasks; nlinarith)

theorem tail (h : 0 < b) : 2*axes b ≤ 2*unit b*(2*unit b) := by
  have := u2 h
  unfold axes; nlinarith

theorem odd (h : 0 < b) : axes b%2=1 := by
  have e : 0 < b*b := Nat.mul_pos h h
  obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le e
  unfold axes unit
  rw [ha,pow_add,pow_one,mul_pow]
  omega

theorem field_size (h : 0 < b) : b ≤ copies b := by
  have e := (bp b).le.trans (bu h)
  have hh : unit b ≤ unit b^4 := by
    simpa only [pow_one] using (Nat.pow_le_pow_right
      (show 0 < unit b by have := u2 h; omega) (by decide : 1 ≤ 4))
  exact e.trans (hh.trans (Nat.le_mul_of_pos_left _ (by decide)))

theorem assemble {F : Type} [Field F] [Fintype F] {n i t : ℕ}
    (h : b%2=1) (hl : 31 ≤ b) (hf : Large F (copies b))
    (h1 : Rate (walsh F (Fin i)) c) (h2 : Rate (walsh F (Fin (i+i))) c)
    (hn : n = reserve b + (axes b + aux b)*(i+i)+t) :
    Rate (walsh F (Fin n)) (step b c+reserve b*3+1+t*3) := by
  have hb : 0 < b := by omega
  have e : 2 ≤ copies b := by
    have := Nat.pow_pos (n:=4) (show unit b > 0 by have := u2 hb; omega)
    unfold copies; omega
  have er : axes b ≤ copies b := (Nat.le_mul_of_pos_right _
    (show 0 < axes b by unfold axes; omega)).trans (square hb)
  exact one_block (hf.two e) hf h (hf.mono (field_size hb)) (pair_count b) (odd hb) er
    (by have := u2 hb; omega) (tail hb) (mask_count b) (copy_bits b) h1 h2 (budget hl) hn

end Fast.Scale
