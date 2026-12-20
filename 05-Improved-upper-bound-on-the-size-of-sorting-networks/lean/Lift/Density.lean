module

public import Lift.TestPay

/-! # Normalization and degenerate populations -/
@[expose] public section

namespace VariableTree.Analysis

open DarbouxLog QReal SubtreeBudgetLog SubtreeBudget SubtreeBudgetWords SubtreeBudgetTree SubtreeBudgetNet SubtreeBudgetPerm SubtreeBudgetSplit SubtreeBudgetComb SubtreeBudgetProb Profiles Profiles.Sampling

variable {K Z M L H n k i t d m j : Nat}

theorem div_eq_zero (x : Rat) : x/0=0 := by simp [Rat.div_def]

theorem div_both {a b c : Rat} (hc : 0<c) : (a/c)/(b/c)=a/b := by
  rw [Rat.div_def a,Rat.div_def b,Rat.mul_comm a,Rat.mul_comm b]
  by_cases he : b=0
  · rw [he,Rat.mul_zero,div_eq_zero,div_eq_zero]
  exact rat_mul_div_mul_left (Rat.ne_of_gt (Rat.inv_pos.mpr hc)) he

theorem complement {k n : Nat} (hn : 0<n) (hk : k ≤ n) :
    1-fraction k n=fraction (n-k) n := by
  apply cancel_lt (rat_natCast_pos hn)
  have hl := (ratio hk).minus
  have hh := frac_eq (a:=n-k) hn
  grind

theorem frac_div (Z K : Nat) (hn : 0<n) : fraction Z n / fraction K n = fraction Z K :=
  div_both (rat_natCast_pos hn)

theorem zeds (hM : 0 < M) (h : Legal M (L+H) L) :
    let p := fraction (L+H) (2*M)
    let δ := fraction (H-L) (2*M)
    δ/(1-p) = zed (M-L) (H-L) ∧ δ/p = zed H (H-L) := by
  have hn : 0<2*M := by omega
  obtain ⟨ha,hb⟩ := h
  dsimp only
  rw [complement hn (by omega),frac_div _ _ hn,frac_div _ _ hn,zed,zed]
  rw [show 2*(M-L)-(H-L)=2*M-(L+H) by omega, show 2*H-(H-L)=L+H by omega]
  exact ⟨rfl,rfl⟩

theorem pop_bounds (hM : 0<M) (h : Legal M (L+H) L) :
    let p := fraction (L+H) (2*M)
    let δ := fraction (H-L) (2*M)
    0≤p ∧ p≤1 ∧ 0≤δ ∧ δ≤p ∧ δ≤1-p ∧
    fraction L M = p-δ ∧ fraction H M = p+δ := by
  obtain ⟨ha,hb⟩ := h
  have hn := rat_natCast_pos hM
  have ht : L+H≤2*M := by omega
  have hl := rat_natCast_nonneg L
  have hh := Rat.natCast_le_natCast.mpr (show H ≤ M by omega)
  have hp := ratio ht
  have hd := ratio (show H-L≤2*M by omega)
  have he := hp.eq
  have hf := hd.eq
  rw [Rat.natCast_mul,Rat.natCast_ofNat,Rat.natCast_add] at he
  rw [Rat.natCast_mul,Rat.natCast_ofNat,cast_diff (by omega)] at hf
  refine ⟨hp.nn,hp.le,hd.nn,?_,?_,?_,?_⟩
  · apply Rat.le_of_mul_le_mul_right _ hn;grind
  · apply Rat.le_of_mul_le_mul_right _ hn;grind
  · have := frac_eq (a:=L) hM
    apply cancel_lt hn;grind
  · have := frac_eq (a:=H) hM
    apply cancel_lt hn;grind

theorem piece_frac (K Z : Nat) (h : Z≤K) :
    2*piece (fraction Z K) = fraction Z (K+Z) := by
  have hx := (ratio h).nn
  have hy : 0 < 2*(1+fraction Z K) := by grind
  unfold piece
  rw [Rat.div_def, ← Rat.mul_assoc, ← Rat.div_def]
  apply (show ∀ x y z : Rat, 0<y → x=y*z → x/y=z from by
    intro x y z hp ht;subst x
    rw [Rat.mul_comm,Rat.div_def,Rat.mul_assoc,Rat.mul_inv_cancel _ (Rat.ne_of_gt hp),Rat.mul_one]) _ _ _ hy
  by_cases hk : K=0
  · subst K;rw [show Z=0 by omega];decide +kernel
  have h₀ := (ratio h).eq
  have h₁ := (ratio (show Z≤K+Z by omega)).eq
  rw [Rat.natCast_add] at h₁
  apply cancel_lt (rat_natCast_pos (show 0<K by omega))
  grind

theorem impact_piece (k s t : Nat) (h : s ≤ k) :
    impact k s t = 2*piece (fraction s k)*t := by
  rw [impact,piece_frac _ _ h]
  unfold fraction; rw [Rat.div_def,Rat.div_def];grind

theorem frac_nn (x y : Nat) : 0 ≤ fraction x y := by
  by_cases hy : y=0
  · subst y; rw [fraction,Rat.natCast_ofNat,div_eq_zero];exact Rat.le_refl
  exact rat_div_nonneg (rat_natCast_nonneg _) (rat_natCast_pos (by omega))

theorem impact_nn (k s t : Nat) : 0 ≤ impact k s t :=
  rat_mul_nonneg (rat_natCast_nonneg _) (frac_nn _ _)

theorem impact_le (h : 2*t≤k+i) :
    2*impact k i t ≤ (i:Rat) := by
  have hf : 2*fraction t (k+i) ≤ 1 := by
    by_cases he : k+i=0
    · rw [he,fraction,Rat.natCast_ofNat,div_eq_zero];grind
    have ha := Rat.natCast_le_natCast.mpr h
    rw [Rat.natCast_mul,Rat.natCast_ofNat] at ha
    have hb := (ratio (show t≤k+i by omega)).eq
    apply Rat.le_of_mul_le_mul_right _ (rat_natCast_pos (show 0<k+i by omega))
    grind
  have := Rat.mul_le_mul_of_nonneg_left hf (rat_natCast_nonneg i)
  unfold impact;grind

theorem counts_at {p : DataAt j} (hp : feasible d m p) :
    let u := stat p
    2*u.low ≤ (width (d+j) m-u.ones)+u.mixed ∧ 2*u.high ≤ u.ones+u.mixed := by
  cases p with
  | leaf => simp [stat]
  | @fork j p q =>
    have hl := hp.2.2.left
    have hh := hp.2.2.right
    have hp₀ := (mixed_bounds hp.1).2
    have hq₀ := (mixed_bounds hp.2.1).1
    simp only [stat,Stat.join,ones_eq]
    change 2*(stat p).mixed ≤ (2*width (d+j) m - _) + _ ∧ _
    omega

end VariableTree.Analysis
