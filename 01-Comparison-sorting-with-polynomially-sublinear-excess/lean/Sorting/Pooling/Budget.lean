module

public import Sorting.Pooling.Margins

@[expose] public section

/-!
# Choosing an integral reserve and assembling the normalized program
-/

namespace Sorting.Pooling
open Finset

noncomputable section


open Fold Gear
open Tourney (size)
set_option exponentiation.threshold 10000
namespace Growth
variable {B M x : ℝ} {m : ℕ} (t : Growth B M x m)
include t

theorem choose_N :
    ∃ N : ℕ, 0 < N ∧ (N:ℝ) ≤ M/10^10 ∧
      B*M/2 ≤ B*x^80*N ∧ B*x^80*N ≤ B*M ∧
      6*(B*M) ≤ B*x^110*((N:ℝ)/10000) := by
  have hp := t.mp
  have hx := t.xp
  have hb := t.bp
  let N := ⌊M/x^80⌋₊
  have h₁ : (N:ℝ)*x^80 ≤ M :=
    (le_div_iff₀ (pow_pos hx 80)).mp (Nat.floor_le (by positivity))
  have h₂ : M < ((N:ℝ)+1)*x^80 :=
    (div_lt_iff₀ (pow_pos hx 80)).mp (Nat.lt_floor_add_one _)
  have hh : M/2 ≤ (N:ℝ)*x^80 := by
    linarith only [h₂,t.enough (by decide : 80 < 7000),pow_pos hx 80]
  have hn := pos_of_mul_pos_left (lt_of_lt_of_le (by positivity) hh) (pow_pos hx _).le
  refine ⟨N,Nat.cast_pos.mp hn,?_,?_,?_,?_⟩
  · linarith only [mul_le_mul_of_nonneg_left (t.many (by decide : 0 < 80)) hn.le,h₁,hn]
  · linarith only [mul_le_mul_of_nonneg_left hh hb.le]
  · linarith only [mul_le_mul_of_nonneg_left h₁ hb.le]
  · have ht := mul_le_mul_of_nonneg_left (t.gap (by decide : 80 < 110)) hn.le
    linarith only [mul_le_mul_of_nonneg_left ht hb.le,mul_le_mul_of_nonneg_left hh hb.le,
      mul_pos hb hp]

theorem plan {L T : ℝ} (a : Base L B T) : Constructible L B T M := by
  obtain ⟨n,hn⟩ := t.samples
  obtain ⟨N,h₀,h₁,h₂,h₃,h₄⟩ := t.choose_N
  have hu := (t.dyad 550).le
  have hp := (t.dyad_p 550).le
  let q : Program (64*T) B M (1/x^1030) (x^1000) := {
    s := t.setup a
    r := t.rig hn
    J := m*550
    N := N
    μ := B*x^80
    δ := 1/x^998
    τ := 1/x^180
    mp := t.mp
    sp := pow_pos t.xp _
    np := h₀
    few := h₁
    lower := h₂
    upper := h₃
    wins := h₄
    huge := t.slot_count
    slow := (t.inv_small (by decide)).trans (by norm_num)
    matchSpeed := t.slot_fine
    slots := t.bank_request
    outer := t.first_request (t.setup a)
    inner := t.reverse (t.setup a)
    parts := t.divide
    spare := t.allowance t.indices hu hp le_rfl
    first := t.allowance t.points' hu hp t.price_bound
    second := t.allowance t.starts hu hp t.price_bound
    third := t.allowance (t.labels (by decide : 0 ≤ 6)) (one_le_pow₀ t.one) zero_le_one t.price_bound
    later := fun _ hj => t.allowance (t.labels hj) t.group_size (t.dyad_p _).le t.price_bound
    earlyThin := t.thin t.points' hu
    lateThin := fun _ hj => t.thin (t.labels hj) t.group_size
  }
  exact ⟨_,_,_,q,t.pair a⟩

end Growth

end
end Sorting.Pooling
