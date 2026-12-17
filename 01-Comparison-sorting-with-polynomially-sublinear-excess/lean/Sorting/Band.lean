module

public import Sorting.Growth

@[expose] public section

/-!
# Tournament maxima and their power coordinates
-/

namespace Sorting.Tourney
noncomputable section

def size (j : ℕ) : ℕ := 2^j

theorem size_pos (j : ℕ) : 0 < size j := Nat.two_pow_pos _
theorem sizeR (j : ℕ) : (size j : ℝ) = 2^j := Nat.cast_pow _ _
theorem size_one (j : ℕ) : 1 ≤ (size j:ℝ) := by exact_mod_cast size_pos j
theorem size_succ (j : ℕ) : size (j+1) = size j * 2 := pow_succ _ _
theorem size_mono {i j : ℕ} (h : i ≤ j) : size i ≤ size j :=
  Nat.pow_le_pow_right (by decide) h

def rad (j : ℕ) (x : ℝ) := x ^ (size j:ℝ)⁻¹

variable {x y u : ℝ} {i j : ℕ}

theorem rad_nn (j : ℕ) (h : 0 ≤ x) : 0 ≤ rad j x := Real.rpow_nonneg h _
theorem rad_p (j : ℕ) (h : 0 < x) : 0 < rad j x := Real.rpow_pos_of_pos h _
theorem rad_mono (j : ℕ) (h : 0 ≤ x) (he : x ≤ y) : rad j x ≤ rad j y :=
  Real.rpow_le_rpow h he (by positivity)
theorem rad_lt (j : ℕ) (h : 0 ≤ x) (he : x < y) : rad j x < rad j y :=
  Real.rpow_lt_rpow h he (inv_pos.mpr (Nat.cast_pos.mpr (size_pos j)))
theorem rad_pow (j : ℕ) (h : 0 ≤ x) : rad j (x^size j) = x :=
  Real.pow_rpow_inv_natCast h (size_pos j).ne'
theorem pow_rad (j : ℕ) (h : 0 ≤ x) : rad j x ^ size j = x :=
  Real.rpow_inv_natCast_pow h (size_pos j).ne'

theorem pow_gap (hx : 0 ≤ x) (hxy : x ≤ y) (n : ℕ) :
    (n:ℝ)*(y-x)*x^n ≤ y*(y^n-x^n) ∧ y*(y^n-x^n) ≤ (n:ℝ)*(y-x)*y^n := by
  have hy := hx.trans hxy
  induction n with
  | zero => simp
  | succ n ih =>
    have h₁ := mul_le_mul_of_nonneg_left ih.1 hy
    have h₂ := mul_le_mul_of_nonneg_left ih.2 hy
    have ha := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hx hxy n) (mul_nonneg hy (sub_nonneg.mpr hxy))
    have hb := mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) n)
      (sq_nonneg (y-x))) (pow_nonneg hx n)) (show (0:ℝ) ≤ 1 from zero_le_one)
    have hc := mul_nonneg (sq_nonneg (y-x)) (pow_nonneg hx n)
    rw [Nat.cast_succ,pow_succ,pow_succ]
    constructor
    · linarith only [h₁,hb,hc]
    · linarith only [h₂,ha]

theorem pow_gap_scaled (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ u) {n : ℕ} (hn : 0 < n) :
    u*(y^n-x^n) ≤ (n:ℝ)*(y-x)*u^n := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hp := hx.trans_lt hxy
  have h := (pow_gap hx hxy.le (n+1)).2
  apply (mul_le_mul_iff_of_pos_left hp).mp
  have h' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le hy n)
    (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) (n+1))
      (sub_nonneg.mpr hxy.le)) hp.le) (hp.le.trans hy))
  have h'' := mul_le_mul_of_nonneg_left h (hp.le.trans hy)
  rw [pow_succ u]
  rw [pow_succ y] at h'' ⊢
  simp only [Nat.succ_eq_add_one,pow_succ x,Nat.cast_add,Nat.cast_one] at h' h'' ⊢
  linarith! only [h',h'']

/-- The maximum of a tournament lies in this band. The other items only
have the associated upper bound and the tournament inequalities. -/
structure Band where
  val : Span
  nn : 0 ≤ val.lo

namespace Band
variable (A : Band)

def lo := A.val.lo
def hi := A.val.hi
def len := A.val.len
def Has (x : ℝ) := A.val.Has x
def vol (j : ℕ) := A.hi^size j - A.lo^size j

def reserve (j : ℕ) (L θ : ℝ) :=
  W θ j (factor L θ A.hi) (factor L θ A.len)

theorem nnlo : 0 ≤ A.lo := A.nn
theorem proper : A.lo < A.hi := A.val.lt
theorem hp : 0 < A.hi := A.nnlo.trans_lt A.proper
theorem lp : 0 < A.len := A.val.pos
theorem len_eq : A.len = A.hi - A.lo := rfl
theorem len_le : A.len ≤ A.hi := sub_le_self _ A.nnlo
theorem vp (j : ℕ) : 0 < A.vol j :=
  sub_pos.mpr (pow_lt_pow_left₀ A.proper A.nnlo (size_pos _).ne')
@[simp] theorem vol_zero : A.vol 0 = A.len := by simp [vol,size,len_eq]
@[simp] theorem reserve_zero (L θ : ℝ) :
    A.reserve 0 L θ = factor L θ A.len := W_zero _ _ _

def power (j : ℕ) : Band :=
  ⟨⟨A.lo^size j, A.hi^size j, pow_lt_pow_left₀ A.proper A.nnlo (size_pos j).ne'⟩,
    pow_nonneg A.nnlo _⟩

def unpower (j : ℕ) : Band :=
  ⟨⟨rad j A.lo, rad j A.hi, rad_lt j A.nnlo A.proper⟩,rad_nn j A.nnlo⟩

@[simp] theorem unpower_lo (j : ℕ) : (A.unpower j).lo = rad j A.lo := rfl
@[simp] theorem unpower_hi (j : ℕ) : (A.unpower j).hi = rad j A.hi := rfl
@[simp] theorem unpower_vol (j : ℕ) : (A.unpower j).vol j = A.len := by
  rw [vol,unpower_hi,unpower_lo,pow_rad j A.hp.le,pow_rad j A.nnlo,len_eq]

theorem unpower_has (j : ℕ) (hx : 0 ≤ x) (h : A.Has (x^size j)) :
    (A.unpower j).Has x := by
  rw [← rad_pow j hx]
  exact ⟨rad_mono _ A.nnlo h.1,rad_mono _ (pow_nonneg hx _) h.2⟩

def parent (j : ℕ) : Box :=
  ⟨A.lo^size j,A.hi^size j,0,A.hi^size j,pow_lt_pow_left₀ A.proper A.nnlo (size_pos j).ne',
    pow_pos A.hp _,pow_nonneg A.nnlo _,le_rfl⟩

theorem parent_area (j : ℕ) : (A.parent j).area = A.vol (j+1)/2 := by
  simp only [parent,Box.area,Box.wx,Box.wy,Box.overlap,
    vol,size_succ,pow_mul]
  rw [max_eq_left (show 0 ≤ A.hi^size j - A.lo^size j from (A.vp j).le)]
  ring

theorem parent_has (j : ℕ) (hx : A.Has x) (hy : 0 ≤ y) (he : y ≤ x) :
    (A.parent j).Has (x^size j) (y^size j) :=
  ⟨pow_le_pow_left₀ A.nnlo hx.1 _,pow_le_pow_left₀ (hy.trans he) hx.2 _,
    pow_nonneg hy _,pow_le_pow_left₀ hy (he.trans hx.2) _,pow_le_pow_left₀ hy he _⟩

end Band

end
end Sorting.Tourney
