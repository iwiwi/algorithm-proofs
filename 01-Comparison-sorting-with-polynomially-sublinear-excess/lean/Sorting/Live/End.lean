module

public import Sorting.Live.Count

@[expose] public section

/-!
# Finishing the remaining sparse set of searches
-/

namespace Sorting.Live.Board
open Finset

noncomputable section

variable {q : Board} {n : ℕ} {P Q : Promise n} {r u v g : Finset (Fin n)}
  {f : q.Map n} {j : q.Level} {a e : ℝ} {x y : Fin n}

theorem empty_due (hd : due u f = ∅) (hx : x ∈ u) : ¬ (f x).done := by
  intro hh
  have he : x ∈ due u f := mem_filter.mpr ⟨hx,hh⟩
  rw [hd] at he
  exact notMem_empty x he

theorem extra_nn (j : q.Level) (he : 0 ≤ e) : 0 ≤ q.extra j e :=
  le_min q.pos.le (mul_nonneg (q.rp j).le he)

theorem fee_nn {l d : ℕ} {s : q.Slot} (hc : q.Cert P r l d x s) :
    0 ≤ q.fee s := by
  cases s with
  | ready => exact Nat.cast_nonneg _
  | wait j a e => exact add_nonneg (q.price_nn j) (extra_nn j hc.2.1)

theorem finish_price (j : q.Level) :
    (finishCost (q.D j) q.m:ℝ) ≤ q.price j + q.t := by
  have hp : (1:ℝ) ≤ q.D j + q.m + 1 := by
    linarith only [q.one j,Nat.cast_nonneg (α := ℝ) q.m]
  have he : q.D j + q.m + 1 ≤ q.D j*((q.m:ℝ)+2) := by
    linarith only [q.one j,mul_le_mul_of_nonneg_left (q.one j) (Nat.cast_nonneg (α := ℝ) q.m)]
  have hl := lg_mono (zero_lt_one.trans_le hp) he
  have hg : lg (q.D j*((q.m:ℝ)+2)) = lg (q.D j) + lg (q.m+2:ℝ) :=
    Real.logb_mul (q.dp j).ne' (by positivity)
  unfold finishCost
  linarith only [hl,hg,q.fits j,q.penalty,Nat.ceil_lt_add_one (lg_nonneg hp)]

def endCost : q.Slot → ℕ
  | .wait i _ _ => finishCost (q.D i) q.m
  | .ready k => k

theorem finish_one (hc : Sound P r u f) (hd : due u f = ∅) (hx : x ∈ u) :
    Window P r x (endCost (f x)) u.card ∧
    (endCost (f x):ℝ) ≤ q.fee (f x) +
        ∑ i : q.Level, if (f x).level = some i then (q.t:ℝ) else 0 := by
  have he := hc x hx
  cases hv : f x with
  | ready k => exact False.elim (empty_due hd hx (by rw [hv];trivial))
  | wait i a e =>
    rw [hv] at he
    obtain ⟨ha,he,hw,hi⟩ := he
    have hp := q.dp i
    constructor
    · apply Window.of_real ha (L := q.D i+e)
      · exact fun ρ hρ => ⟨(hi ρ hρ).1,by linarith only [(hi ρ hρ).2]⟩
      · change _ ≤ (2:ℝ)^⌈lg (q.D i + q.m+1:ℝ)⌉₊
        exact le_trans (by linarith only [hw] : _ ≤ q.D i+q.m+1) (lg_ceil_pow (by positivity))
    rw [endCost,fee]
    apply le_trans (finish_price i)
    rcases lt_or_ge e (q.W i) with h|h
    · simp only [Slot.level,ite_eq_left h,Option.some.injEq,sum_ite_eq,mem_univ,ite_true]
      linarith only [extra_nn (q := q) i he]
    · have hl := mul_le_mul_of_nonneg_left h (q.rp i).le
      rw [q.rw' i] at hl
      simp only [Slot.level,ite_eq_right h.not_gt,reduceCtorEq,ite_false,sum_const_zero,extra,
        min_eq_left hl,add_zero]
      exact le_rfl


def leftover (q : Board) := (q.J:ℝ)*(((3*q.G*q.t:ℕ):ℝ)*q.H*q.t)

theorem last (hr : Known P r) (hu : Disjoint r u) (hp : ∃ ρ, P ρ)
    (hc : Sound P r u f) (hd : due u f = ∅) (hs : ∀ i, Stable u f i)
    (ht : (r.card:ℝ) ≤ q.N+q.m) {b : ℝ}
    (cont : ∀ Q : Promise n, (∀ ρ, Q ρ → P ρ) → Known Q (r ∪ u) → CanSort Q b) :
    CanSort P (b + Φ u f + q.leftover) := by
  apply (insert_many hu hr (fun z => endCost (f z))
    (fun _ hx => (finish_one hc hd hx).1) cont).mono (fun _ h => h)
  have he := sum_le_sum (s := u) (fun _ hx => (finish_one hc hd hx).2)
  rw [sum_add_distrib,sum_comm (s := u) (t := univ)] at he
  have hf : ∑ i : q.Level, ∑ z ∈ u, (if (f z).level = some i then (q.t:ℝ) else 0)
      ≤ q.leftover := by
    apply le_trans (b := ∑ _i : q.Level, ((3*q.G*q.t:ℕ):ℝ)*q.H*q.t)
    · apply sum_le_sum
      intro i _
      rw [←sum_filter,sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (slender (hs i) hp hc ht) q.pos.le
    · simp [leftover,Level]
  unfold Φ
  linarith only [he,hf]


end
end Sorting.Live.Board
