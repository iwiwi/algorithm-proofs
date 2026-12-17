module

public import Sorting.Live.Mesh

@[expose] public section

/-!
# From a local price at each length to the discrete group interface
-/

namespace Sorting.Live
open Finset

noncomputable section


variable {t : ℕ} {N d D : ℝ}

theorem shorter (ht : (10:ℝ) ≤ t) (hd : 0 < d) (hp : 0 < D)
    (h : d ≤ (D+2*(D/t))/2) : lg d + 1/t < lg D := by
  have ht' : 0 < (t:ℝ) := by linarith only [ht]
  have hw := div_le_div_of_nonneg_left hp.le (by norm_num) ht
  have he : 2*d^2 ≤ D^2 := by
    have hh : d ≤ 3/5*D := by linarith only [h,hw]
    linarith only [pow_le_pow_left₀ hd.le hh 2, sq_nonneg D,hp]
  have hl := lg_mono (by positivity) he
  have hx : lg (2*d^2) = lg 2 + lg (d^2) := Real.logb_mul (by norm_num) (by positivity)
  have hy : lg 2 = 1 := by simpa using lg_two_pow 1
  rw [hx,hy,show lg (d^2) = (↑(2:ℕ):ℝ)*lg d from Real.logb_pow _ _ _,
    show lg (D^2) = (↑(2:ℕ):ℝ)*lg D from Real.logb_pow _ _ _,Nat.cast_ofNat] at hl
  linarith only [hl,one_div_le_one_div_of_le (by norm_num) ht]

namespace Sizing
variable (s : Sizing t N)

include s in
theorem reach (j : Levels t) : len N j ≤ (N/grain t)*(t:ℝ)^40000 := by
  rw [←grain_eq,div_mul_cancel₀ _ (Nat.cast_pos.mpr s.ng).ne']
  exact min_le_left _ _

theorem supports {θ : ℝ} (j : Levels t) (hp : 0 < θ)
    (hs : Support (N/grain t) (len N j) θ) (hd : 0 < d) (hh : d ≤ s.board.L j/2) :
    1 ≤ value (N/grain t) (len N j)*(s.board.L j/d)^θ ∨
      ∃ i < j, d ≤ len N i ∧ price N i ≤ lg d +
        value (N/grain t) (len N j)*(s.board.L j/d)^θ + 1/t := by
  have ha : len N j ≤ s.board.L j := le_add_of_nonneg_right (mul_nonneg (by norm_num) (s.board.wp _).le)
  have hl := shorter s.ten hd (s.lp j) hh
  have less : d < len N j := by
    by_contra! h
    linarith only [hl,lg_mono (s.lp j) h,one_div_pos.mpr s.tp]
  have support (E : ℝ) (h : d ≤ E) (he : E ≤ len N j) :
      value (N/grain t) E ≤ value (N/grain t) (len N j)*(s.board.L j/d)^θ := by
    have hx := hd.trans_le h
    refine (hs E hx he).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
      (div_pos (s.lp j) hx).le ?_ hp.le) (value_p s.cp (s.lp j)).le)
    exact (div_le_div_of_nonneg_left (s.lp j).le hd h).trans (div_le_div_of_nonneg_right ha hd.le)
  rcases le_total d (N/grain t) with h|h
  · left
    rw [←floor_price s.cp]
    exact support _ h (s.low j)
  obtain ⟨i,hi,hg⟩ := s.cover h (less.le.trans (min_le_left _ _))
  have hx : len N i < len N j := by
    by_contra! hu
    exact (hg.trans_lt hl).not_ge (lg_mono (s.lp j) hu)
  have hij : i < j := lt_of_not_ge (fun h => hx.not_ge (s.monotone j i h))
  right
  refine ⟨i,hij,hi,?_⟩
  unfold price
  linarith only [hg,support _ hi hx.le]

theorem terms (s : Sizing t N) (j : s.board.Level) : Nonempty (s.board.Terms j) := by
  have hl : len N j ≤ s.board.L j :=
    le_add_of_nonneg_right (mul_nonneg (by norm_num) (s.board.wp _).le)
  have ht : (t:ℝ)^10 ≤ N/grain t :=
    (pow_le_pow_right₀ s.one (by decide : 10 ≤ 20)).trans s.coarse
  obtain ⟨z⟩ := available s.cp s.big (s.low j) hl (s.reach j) ht (groups_eq t)
  refine ⟨z.c,z.θ,value (N/grain t) (len N j),z.pos,value_p s.cp (s.lp j),rfl,
    z.pad,z.margin,z.debt,fun d => s.supports j z.pos z.support,?_⟩
  intro n r g P a hr hg hc hw
  exact z.invoke.simulate hr hg hc hw

theorem play (s : Sizing t N) : s.board.Play := Board.play s.terms

end Sizing

end
end Sorting.Live
