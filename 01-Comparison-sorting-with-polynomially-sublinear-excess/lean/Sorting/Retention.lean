module

public import Sorting.Band

@[expose] public section

/-!
# Lift bounds on area-coordinate widths to the physical coordinates
-/

namespace Sorting.Tourney
noncomputable section

def bits : ℕ → ℕ
  | 0 => 1
  | j+1 => 160 + 20*(j+1)

def bins (j : ℕ) : ℕ := 2^bits j
def inflation (j d : ℕ) : ℝ := 4*(bins j : ℝ)*25^d

theorem bins_pos (j : ℕ) : 0 < bins j := Nat.two_pow_pos _
theorem bins_rpos (j : ℕ) : 0 < (bins j:ℝ) := Nat.cast_pos.mpr (bins_pos j)
theorem bins_one (j : ℕ) : 1 ≤ (bins j : ℝ) := by exact_mod_cast bins_pos j
theorem bins_cast (j : ℕ) : (bins j:ℝ) = 2^bits j := by simp [bins]
theorem bits_le (j : ℕ) : (bits j:ℝ) ≤ 160 + 20*(j:ℝ) := by
  cases j <;> simp only [bits] <;> push_cast <;> norm_num
theorem inf_pos (j d : ℕ) : 0 < inflation j d :=
  mul_pos (mul_pos (by norm_num) (bins_rpos _)) (by positivity)
theorem inf_large (j d : ℕ) : 25^d ≤ inflation j d :=
  le_mul_of_one_le_left (by positivity) (by linarith only [bins_one j])

theorem inflation_est (j d : ℕ) : lg ((size j:ℝ)*inflation j d) ≤ spanLoss j d := by
  have h4 : lg 4 = 2 := by rw [show (4:ℝ) = 2^2 by norm_num,lg_two_pow];norm_num
  have h6 : lg 25 ≤ 10 := by
    have h := lg_mono (by norm_num : (0:ℝ)<25) (by norm_num : (25:ℝ) ≤ 2^10)
    rw [lg_two_pow] at h
    exact_mod_cast h
  rw [sizeR,lg_mul (by positivity) (inf_pos _ _),lg_two_pow,inflation,bins_cast,
    lg_mul (by positivity) (by positivity),lg_mul (by positivity) (by positivity),
    h4,lg_two_pow,lg_pow,spanLoss,M]
  linarith only [bits_le j, mul_le_mul_of_nonneg_left h6 (Nat.cast_nonneg (α := ℝ) d),
    Nat.cast_nonneg (α := ℝ) j,Nat.cast_nonneg (α := ℝ) d]

theorem inflation_est' (j d : ℕ) : lg (inflation j d) ≤ spanLoss j d :=
  (lg_mono (inf_pos _ _) (le_mul_of_one_le_left (inf_pos _ _).le (size_one j))).trans
    (inflation_est j d)

variable {A B D : Band} {j d : ℕ}

/-- Bounds on a pair of child maxima. The final disjunction separates the
case in which the old maximum already had a short projection. -/
structure Retention (A B D : Band) (j d : ℕ) : Prop where
  bx : B.hi^size j ≤ A.hi^size j
  dy : D.hi^size j ≤ A.hi^size j
  xu : A.hi^size j ≤ (25:ℝ)^d * B.hi^size j
  wy : A.hi^size j ≤ inflation j d * D.vol j
  wx : A.hi^size j ≤ inflation j d * B.vol j ∨
    (A.vol j ≤ (25:ℝ)^d * B.vol j ∧ A.hi^size j ≤ 2*A.lo^size j)

theorem cap_loss (h : A.hi^size j ≤ inflation j d * B.hi^size j) :
    (2:ℝ)^j * lg (A.hi/B.hi) ≤ spanLoss j d := by
  have hm : (A.hi/B.hi)^size j ≤ inflation j d := by
    rw [div_pow,div_le_iff₀ (pow_pos B.hp _)]
    exact h
  apply le_trans _ (inflation_est' j d)
  rw [← sizeR,← lg_pow]
  exact lg_mono (pow_pos (div_pos A.hp B.hp) _) hm

theorem width_loss (hb : B.hi ≤ A.hi) (h : A.hi^size j ≤ inflation j d * B.vol j) :
    lg (A.hi/B.len) ≤ spanLoss j d := by
  apply le_trans _ (inflation_est _ _)
  apply lg_mono (div_pos A.hp B.lp)
  rw [div_le_iff₀ B.lp]
  apply (mul_le_mul_iff_of_pos_right (pow_pos A.hp (size j))).mp
  have h₁ : A.hi*B.vol j ≤ (size j:ℝ)*B.len*A.hi^size j :=
    pow_gap_scaled B.nnlo B.proper hb (size_pos _)
  linarith only [mul_le_mul_of_nonneg_left h A.hp.le,
    mul_le_mul_of_nonneg_left h₁ (inf_pos j d).le]

theorem carried_loss (hb : B.hi ≤ A.hi)
    (h : A.vol j ≤ (25:ℝ)^d * B.vol j) (hl : A.hi^size j ≤ 2*A.lo^size j) :
    lg (A.len/B.len) ≤ spanLoss 0 d := by
  have ha : (size j : ℝ)*A.len*A.lo^size j ≤ A.hi*A.vol j :=
    (pow_gap A.nnlo A.proper.le _).1
  have hb' : A.hi*B.vol j ≤ (size j:ℝ)*B.len*A.hi^size j :=
    pow_gap_scaled B.nnlo B.proper hb (size_pos _)
  have hp := (Nat.cast_pos (α := ℝ)).mpr (size_pos j)
  have he : A.len/B.len ≤ 2*25^d := by
    rw [div_le_iff₀ B.lp]
    apply (mul_le_mul_iff_of_pos_right (mul_pos hp (pow_pos A.hp (size j)))).mp
    have hu := mul_le_mul_of_nonneg_left hl (mul_pos hp A.lp).le
    have hs := mul_le_mul_of_nonneg_left h A.hp.le
    have hw := mul_le_mul_of_nonneg_left hb' (show (0:ℝ) ≤ 25^d by positivity)
    linarith only [ha,hu,hs,hw]
  apply le_trans _ (inflation_est' 0 d)
  exact lg_mono (div_pos A.lp B.lp) (he.trans (mul_le_mul_of_nonneg_right
    (by linarith only [bins_one 0]) (by positivity)))

theorem Retention.shrink (h : Retention A B D j d) :
    Shrink j d A.hi A.len B.hi D.hi B.len D.len := by
  have hx := (pow_le_pow_iff_left₀ B.hp.le A.hp.le (size_pos j).ne').mp h.bx
  have hy := (pow_le_pow_iff_left₀ D.hp.le A.hp.le (size_pos j).ne').mp h.dy
  refine ⟨B.hp,D.hp,B.lp,D.lp,hx,hy,
    cap_loss (h.xu.trans (mul_le_mul_of_nonneg_right (inf_large j d) (pow_pos B.hp _).le)),
    cap_loss (h.wy.trans (mul_le_mul_of_nonneg_left (sub_le_self _ (pow_nonneg D.nnlo _))
      (inf_pos j d).le)),?_,width_loss hy h.wy⟩
  rcases h.wx with h'|⟨h',h''⟩
  · exact Or.inl (width_loss hx h')
  · exact Or.inr (carried_loss hx h' h'')

theorem Band.initial {L θ : ℝ} (ht : 0 ≤ θ) (hs : θ*H ≤ 1) (hL : 0 < L)
    (hu : B.hi ≤ L) (h : L^size j ≤ inflation j 0 * B.vol j) :
    B.reserve j L θ ≤ (2:ℝ)^j + (H+3*K)*θ*(2:ℝ)^j := by
  let A : Band := ⟨⟨0,L,hL⟩,le_rfl⟩
  have ha : A.hi^size j ≤ inflation j 0 * B.vol j := h
  have hv : B.vol j ≤ B.hi^size j := sub_le_self _ (pow_nonneg B.nnlo _)
  exact root_price ht hs hL B.hp B.lp hu (cap_loss (ha.trans
    (mul_le_mul_of_nonneg_left hv (inf_pos j 0).le))) (width_loss (A := A) hu ha)

end
end Sorting.Tourney
