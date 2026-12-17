module

public import Sorting.Pooling.Concrete

@[expose] public section

/-!
# A common choice of tournament size at two requested precisions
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

theorem lip {i : ℕ} (hi : i ≤ 1000) : 1/(1/x^i) ≤ (size (2*(m*550)+20):ℝ) := by
  rw [one_div,one_div,inv_inv,←t.dyad]
  apply Nat.cast_le.mpr
  apply Nat.pow_le_pow_right (by decide : 0 < 2)
  exact (Nat.mul_le_mul_left m hi).trans (by omega)

theorem room {a : ℝ} (ha : a ≤ B*x^80) : a*(size (m*550):ℝ) ≤ 1/4 := by
  rw [t.dyad]
  apply (mul_le_mul_of_nonneg_right ha (pow_pos t.xp _).le).trans
  rw [mul_assoc,←pow_add]
  exact (t.small (by decide)).trans (by norm_num)

theorem room' (k : ℕ) (_ : k ≤ 80) : B*x^k ≤ B*x^80 :=
  mul_le_mul_of_nonneg_left (pow_le_pow_right₀ t.one (by assumption)) t.bp.le

theorem reach {a : ℝ} {k i : ℕ} (he : k+1+i < 1000) (hk : a ≤ B*x^k) :
    Crown.reach a (m*550) ≤ 1/x^i := by
  have hx := t.xp
  have hp := t.bp
  rw [Crown.reach,mul_assoc]
  apply le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul hk t.levels.2 (by positivity) (by positivity)) (by norm_num : (0:ℝ) ≤ 8))
  rw [le_div_iff₀ (pow_pos hx _),mul_assoc B,←pow_succ,mul_assoc 8,mul_assoc B,←pow_add]
  linarith only [t.small he]

theorem request {N L a δ : ℝ} {A : Type} (r : Crown.Request A N)
    {i k : ℕ} (hik : k+1+i < 1000) (hk : k ≤ 80)
    (ha : 0 < a) (ha' : a ≤ B*x^k)
    (hd : 1/x^i ≤ δ) (hd' : δ ≤ 1/10^30)
    (hl : 1/200 ≤ L) (hu : L ≤ 1) (hn : |L-N| ≤ δ)
    (hw : ∀ j ∈ r.s, 2*(r.hi j-r.lo j) ≤ δ*N)
    (hr : ∀ j ∈ r.s, 1/4096 ≤ r.lo j) :
    Crown.Fits r B L a δ (m*550) := by
  have hh := one_div_pos.mpr (pow_pos t.xp i)
  refine ⟨⟨t.bp,t.tiny,hl,hu⟩,t.levels.1,ha,t.room (ha'.trans (t.room' _ hk)),
    hh.trans_le hd,(one_div_le_one_div_of_le hh hd).trans (t.lip (by omega)),
    (t.reach hik ha').trans hd,hn,hw,?_⟩
  intro j hj
  linarith only [hr j hj,hd',floor_small t.bp t.tiny,t.tiny]

end Growth

end
end Sorting.Pooling
