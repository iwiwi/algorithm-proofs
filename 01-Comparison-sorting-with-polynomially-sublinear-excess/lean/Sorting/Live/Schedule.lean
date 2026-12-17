module

public import Sorting.Live.Adapter

@[expose] public section

/-!
# Costs of batches and the global schedule
-/

namespace Sorting.Live
open Finset

noncomputable section


set_option exponentiation.threshold 90000

variable {N : ℝ} {t : ℕ}
namespace Sizing
variable (s : Sizing t N)

theorem allowance : s.board.allow ≤ 2/t := by
  change ((↑(t^2+1:ℕ):ℝ)*(3*(t:ℝ)*density t*t*t)) + 1/t ≤ _
  rw [Nat.cast_add,Nat.cast_pow,Nat.cast_one,density]
  have hp := s.tp
  field_simp
  have h₁ := one_le_pow₀ (n := 2) s.one
  have h₂ := mul_le_mul_of_nonneg_right s.ten (pow_nonneg hp.le 2)
  linarith only [h₁,h₂]

theorem extra : s.board.leftover ≤ (batch t:ℝ)/t := by
  have hp := s.tp
  change ((↑(t^2+1:ℕ):ℝ)*(((3*grain t*t:ℕ):ℝ)*groups t*t)) ≤ _
  rw [Nat.cast_add,Nat.cast_pow,Nat.cast_one,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,
    grain_eq,groups_eq,batch_eq,le_div_iff₀ hp]
  have ht := mul_le_mul_of_nonneg_right s.ten (pow_nonneg hp.le 40012)
  linarith only [ht,pow_pos hp 40012,pow_le_pow_right₀ s.one (by decide : 40010 ≤ 40012)]

theorem begin_price : s.board.price s.board.top ≤ lg N + scale/t := by
  change price N (Fin.last (t^2)) ≤ _
  rw [price,s.high]
  apply add_le_add le_rfl
  apply initial_price s.cp s.np s.tp
  rw [←grain_eq,div_mul_cancel₀ _ (Nat.cast_pos.mpr s.ng).ne']

end Sizing

theorem launch (ht : scale ≤ t) :
    BatchBound (batch t) (start t) (scale/t+3/t) := by
  intro n r u P b h hm hu hr cont
  let N := (r.card:ℝ)+1
  let s : Sizing t N := ⟨ht,(Nat.cast_le.mpr h).trans (le_add_of_nonneg_right zero_le_one)⟩
  apply (Board.begin_batch s.play hr hu hm rfl cont).mono (fun _ h => h)
  change b+(batch t:ℝ)*s.board.price s.board.top+(batch t:ℝ)*s.board.allow+
    s.board.leftover ≤ b+(batch t:ℝ)*lg N+(batch t:ℝ)*(scale/t+3/t)
  have hp := Nat.cast_nonneg (α := ℝ) (batch t)
  have hh : 3/(t:ℝ) = 2/t+1/t := by ring
  rw [hh]
  have ha := s.extra
  rw [←mul_one (batch t:ℝ),mul_div_assoc] at ha
  linarith only [ha,mul_le_mul_of_nonneg_left s.begin_price hp,
    mul_le_mul_of_nonneg_left s.allowance hp]

theorem overhead (ht : scale ≤ t) : (start t + batch t)*t ≤ t^degree := by
  have h₁ : 2 ≤ t := Nat.cast_le (α := ℝ) |>.mp
    (by rw [Nat.cast_ofNat];linarith only [ht,scale_first])
  have he : batch t ≤ start t :=
    Nat.pow_le_pow_right (by omega : 0 < t) (show 40013 ≤ 40020 by decide)
  calc
    _ ≤ (start t * t)*t := Nat.mul_le_mul_right _
      ((show start t + batch t ≤ start t*2 by omega).trans (Nat.mul_le_mul_left _ h₁))
    _ = _ := by rw [start,←pow_succ,←pow_succ];rfl

variable {n j : ℕ} {P : Promise n} {r : Finset (Fin n)}

theorem insert (ht : scale ≤ t) (hj : t^degree ≤ j) (hr : Known P r) (he : j = n-r.card) :
    CanSort P (ent n - ent r.card + (j:ℝ)*((scale+4)/t)) := by
  have hp := sp.trans_le ht
  have hs := sp
  have hu := BatchBound.schedule (launch ht)
    (show 0 < batch t from Nat.pow_pos (Nat.cast_pos.mp hp)) (by positivity) hr
  apply hu.mono (fun _ h => h)
  have h₀ : ((start t:ℝ)+batch t) ≤ (j:ℝ)/t := by
    rw [le_div_iff₀ hp]
    exact_mod_cast (overhead ht).trans hj
  have hl : ((start t-r.card:ℕ):ℝ) ≤ start t := Nat.cast_le.mpr (Nat.sub_le _ _)
  have hje : (j:ℝ) = (n:ℝ)-r.card := by rw [he,Nat.cast_sub (card_le_n _)]
  unfold Sorting.budget
  rw [←hje]
  simp only [div_eq_mul_inv] at h₀ ⊢
  linarith only [h₀,hl]

end
end Sorting.Live
