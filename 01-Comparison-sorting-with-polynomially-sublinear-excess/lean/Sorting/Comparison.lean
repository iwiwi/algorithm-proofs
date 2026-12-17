module

public import Sorting.Yield

@[expose] public section

/-!
# Comparing real tournament prices to the reference credit

Skip only very long jumps between successive ranks. Each such jump has
exponentially small weight, leaving enough precision for the other jumps.
-/

namespace Sorting.Tourney
noncomputable section

variable {r n j k d : ℕ} {F : ℝ → ℝ} {L M : ℝ}

theorem start_two (h : TestFn F L) (hf : Flat r F) (hr : 2 ≤ r)
    (hn : 0 < n) (hd : bins r ∣ n) (he : bins 1 ∣ n)
    (hu : Flat 1 (diffuse n r F)) :
    target n 1 (diffuse n r F) ≤ aged 2 r F + 16*edgeLoss 2 := by
  have ht := aged_step h hf (by omega) hn hd (by decide : 0 < 1)
  have hv := base_lower (h.diff hn r) hu hn he
  change diffuse n 1 (diffuse n r F) 1/8 ≤ _
  have hl := loss_mono hr
  rw [loss_succ 1] at hl ⊢
  linarith only [ht, hv, hl, aged_nonneg h 1 r,loss_pos 1]

theorem transit (h : TestFn F L) (hf : Flat r F) (hr : 0 < r) (hn : 0 < n)
    (hd : bins r ∣ n) (hk : 2 ≤ k)
    (hs' : target n (k-1) (diffuse n r F) ≤ aged k r F + err (r-1) +
      16*edgeLoss k + M)
    (ih : ∀ j, k ≤ j → j < r → ideal n j (diffuse n r F) ≤
        value j (diffuse n r F) 1 + err j)
    (d : ℕ) (heu : k+d ≤ r) :
    target n (k+d-1) (diffuse n r F) ≤
      aged (k+d) r F + err (r-1) + 16*edgeLoss k + M / (size d:ℝ) := by
  induction d with
  | zero => simpa only [Nat.add_zero,show size 0 = 1 from rfl,Nat.cast_one,div_one] using hs'
  | succ d q =>
    have hl : k+d < r := heu
    have hv := ih (k+d) (by omega) hl
    have hh := aged_step h hf hr hn hd (by omega : 0 < k+d)
    have ht : target n (k+d) (diffuse n r F) =
        (target n (k+d-1) (diffuse n r F) + ideal n (k+d) (diffuse n r F))/2 := by
      have hz := target_step n (k+d-2) (diffuse n r F)
      rw [Nat.sub_add_cancel (by omega : 2 ≤ k+d),show k+d-2+1 = k+d-1 by omega] at hz
      exact hz
    rw [show k+(d+1)-1 = k+d from rfl,ht,show k+(d+1) = k+d+1 by omega,size_succ,Nat.cast_mul,Nat.cast_ofNat,← div_div]
    linarith only [hv,hh, q hl.le, err_mono (by omega : k+d ≤ r-1),
      loss_mono (by omega : k ≤ k+d),loss_mono (by omega : k ≤ r),loss_pos k]

theorem compare_target (h : TestFn F L) (hf : Flat r F) (hr : 0 < r) (hn : 0 < n)
    (hd : bins r ∣ n) (hk : 2 ≤ k) (he : k ≤ r)
    (hs' : target n (k-1) (diffuse n r F) ≤ aged k r F + err (r-1) +
      16*edgeLoss k + M)
    (ih : ∀ j, k ≤ j → j < r → ideal n j (diffuse n r F) ≤
        value j (diffuse n r F) 1 + err j)
    (hu : err (r-1) + 16*edgeLoss k + M / (size (r-k):ℝ) ≤ err r) :
    ideal n r F ≤ value r F 1 + err r := by
  have hh := transit h hf hr hn hd hk hs' ih (r-k) (by omega)
  rw [Nat.add_sub_of_le he] at hh
  change target n (r-1) (diffuse n r F) ≤ aged r r F + err r
  linarith only [hu,hh]

end
end Sorting.Tourney
