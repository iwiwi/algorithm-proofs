module

public import Sorting.Pooling.CGrid

@[expose] public section

/-!
# An exact lower bound from weighted ranges of requested endpoints
-/

namespace Sorting.Crown
open Tourney
open Finset

noncomputable section


open Tourney (TestFn size step rootAt rootAt_mem diffuse)
variable {A : Type} {n J : ℕ} {N K : ℝ} {F : ℝ → ℝ}

structure Request (A : Type) (N : ℝ) where
  s : Finset A
  lo : A → ℝ
  hi : A → ℝ
  fraction : A → ℝ
  np : 0 < N
  ok : ∀ i ∈ s, Slot N (lo i) (hi i)
  frac : ∀ i ∈ s, In01 (fraction i)
  cap : ∀ y : ℝ, (∑ i ∈ s, if seen (lo i) (hi i) y then fraction i else 0) ≤ 1

namespace Request
variable (r : Request A N) {w : A → ℝ}

def mass (i : A) :=
  (coordinate N (r.hi i)-coordinate N (r.lo i))*r.fraction i/4

def Covers (w : A → ℝ) (F : ℝ → ℝ) : Prop :=
  ∀ x, In01 x → ∀ i ∈ r.s, seen (r.lo i) (r.hi i) (scaled N x) → w i ≤ F x

theorem mass_nn (i) (hi : i ∈ r.s) : 0 ≤ r.mass i :=
  div_nonneg (mul_nonneg (sub_nonneg.mpr ((r.ok i hi).bounds r.np).2) (r.frac i hi).1)
    (by norm_num)

theorem pointwise (hw : r.Covers w F) (hf : TestFn F K) {x : ℝ} (hx : In01 x) :
    (∑ i ∈ r.s, if seen (r.lo i) (r.hi i) (scaled N x) then r.fraction i*w i else 0) ≤ F x := by
  apply le_trans _ ((mul_le_of_le_one_right (hf.unit x hx).1 (r.cap (scaled N x))))
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  split
  next h => rw [mul_comm];exact mul_le_mul_of_nonneg_right (hw _ hx _ hi h) (r.frac i hi).1
  next => simp

theorem finite (hn : 0 < n) (hu : ∀ i ∈ r.s, In01 (w i)) (hw : r.Covers w F)
    (hf : TestFn F K) :
    (n:ℝ) * (4 * ∑ i ∈ r.s, r.mass i * w i) ≤
      (∑ k ∈ range n, F (rootAt 1 n k)) + r.s.card := by
  have hb := sum_le_sum (s := r.s) (fun i hi => (r.ok i hi).sum r.np hn
    ((r.frac i hi).mul (hu i hi)))
  rw [sum_add_distrib,sum_comm,sum_const,nsmul_eq_mul,mul_one] at hb
  apply le_trans _ (hb.trans (add_le_add (sum_le_sum
    (fun k hk => r.pointwise hw hf (rootAt_mem _ hn (mem_range.mp hk).le))) le_rfl))
  rw [mul_sum,mul_sum]
  exact sum_le_sum (fun i _ => le_of_eq (by unfold mass;ring))

theorem price_bound (hu : ∀ i ∈ r.s, In01 (w i)) (hw : r.Covers w F)
    (hf : TestFn F K) {v : ℝ}
    (hm : ∀ m : ℕ, ∃ n, m ≤ n ∧ 0 < n ∧ diffuse n 1 F 1 / 4 ≤ v) :
    ∑ i ∈ r.s, r.mass i * w i ≤ v := by
  let z := ∑ i ∈ r.s, r.mass i * w i
  by_contra! h
  have hp : 0 < 4*(z-v) := mul_pos (by norm_num) (sub_pos.mpr h)
  obtain ⟨m,hg⟩ := exists_nat_gt ((r.s.card:ℝ)/(4*(z-v)))
  obtain ⟨n,hn,hpn,hv⟩ := hm m
  have hs := (div_lt_iff₀ hp).mp (hg.trans_le (Nat.cast_le.mpr hn))
  rw [diffuse,mean,div_le_iff₀ (by norm_num),div_le_iff₀ (Nat.cast_pos.mpr hpn)] at hv
  simp only [one_mul] at hv
  unfold z at hs
  linarith only [hs,hv,r.finite hpn hu hw hf]

theorem mass_bound : ∑ i ∈ r.s, r.mass i ≤ 1/4 := by
  have hf : TestFn (fun _ => 1) 0 :=
    ⟨le_rfl,fun _ _ => ⟨zero_le_one,le_rfl⟩,fun _ _ _ _ => by simp⟩
  have hu (i : A) (_ : i ∈ r.s) : In01 (1:ℝ) := ⟨zero_le_one,le_rfl⟩
  have hw : r.Covers (fun _ => 1) (fun _ => 1) := fun _ _ _ _ _ => le_rfl
  have hh (m : ℕ) : ∃ n, m ≤ n ∧ 0 < n ∧ diffuse n 1 (fun _ => 1) 1 /4 ≤ 1/4 :=
    ⟨m+1,by omega,by omega,by unfold diffuse;rw [mean.const (Nat.succ_pos _)]⟩
  simpa using r.price_bound hu hw hf hh

theorem charge (hu : ∀ i ∈ r.s, In01 (w i)) (hw : r.Covers w F)
    (hf : TestFn F K) (hj : 1 ≤ J) (hk : K ≤ (size (2*J+20):ℝ)) :
    (∑ i ∈ r.s, r.mass i * w i) ≤ value J F 1 + 33/10^6 :=
  r.price_bound hu hw hf (nominal hj hf hk)

end Request

end
end Sorting.Crown
