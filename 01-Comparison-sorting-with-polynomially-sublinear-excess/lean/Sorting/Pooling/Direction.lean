module

public import Sorting.Pooling.Rig

@[expose] public section

/-!
# Moving a representative's request to each member of the same bucket
-/

namespace Sorting.Pooling.Gear
open Finset

noncomputable section


open Fold
variable {B h Z : ℝ} {j : ℕ} {w : Label h (j+1) → ℝ} {p : Label h j}
  {s : Setup Z h} {y z t : Span}

def bias (r : Rig B h) (s : Setup Z h) (w : Label h (j+1) → ℝ) (p : Label h j) :=
  shift r.price (s.expected r.n j p w)

namespace Rig
variable (r : Rig B h)

theorem bias_le (s : Setup Z h) (hw : ∀ d, In01 (w d)) (p : Label h j) :
    |bias r s w p| ≤ B := (shift_le r.price_p.le (expected_unit s r.n p hw)).trans r.price_le

theorem dist (hy : Ready B y) (hp : Fits r.γ r.ρ p y) {ν : ℝ} (hn : |ν| ≤ B) :
    |desired ν y-center p| ≤ r.γ+B := by
  have he := hp.approx r.rg
  have hd : |ν*y.len/2| ≤ B := by
    rw [abs_div,abs_mul,abs_of_pos y.pos,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith only [(mul_le_of_le_one_right (abs_nonneg ν) (ready_len hy)).trans hn,r.bp]
  rw [desired,add_sub_right_comm]
  exact (abs_add_le _ _).trans (add_le_add (estimates he.1 he.2).1 hd)

theorem request_close (hy : Ready B y) (hp : Fits r.γ r.ρ p y) {ν : ℝ} (hn : |ν| ≤ B) :
    |desired ν y-center p| ≤ 1/(r.R:ℝ) := by
  apply (r.dist hy hp hn).trans
  rw [le_div_iff₀ r.R_pos]
  linarith only [r.gap,mul_pos r.bp r.R_pos]

theorem fine_located {ν : ℝ} (hy : Ready B y) (hp : Fits r.γ r.ρ p y)
    (hn : |ν| ≤ B) (hl : 4809/10000 ≤ (r.R:ℝ)*z.len)
    (hh : (r.R:ℝ)*z.len ≤ 4871/10000)
    (hz : |z.mid-desired ν y| ≤ B/10^27) : Located z r.R (center p) := by
  refine ⟨hl,hh,?_⟩
  have he := (abs_sub_le _ _ _).trans (add_le_add hz (r.dist hy hp hn))
  rw [add_comm] at he
  exact (mul_le_mul_of_nonneg_right he r.R_pos.le).trans r.gap

theorem min_length (s : Setup Z h) (hj : j ≤ 6) (hv : On Z j p.2)
    (hp : Fits r.γ r.ρ p y) : 1/10^14 ≤ y.len := by
  have he := hp.approx r.rg
  have ht := (estimates he.1 he.2).2
  have hh := (hv.2.range s.scale).1
  have hl : 1/10^11/2^6 ≤ span p.2.2.2.x j :=
    (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1/10^11) (show 0 < (2:ℝ)^j by positivity)
      (pow_le_pow_right₀ (by norm_num) hj)).trans (div_le_div_of_nonneg_right hh (by positivity))
  linarith only [hl,(abs_le.mp ht).1,r.gt]

theorem across {ν : ℝ} (hn : |ν| ≤ B) (ht : Ready B t) (ht' : 1/10^14 ≤ t.len)
    (hh : (r.R:ℝ)*z.len ≤ 4871/10000)
    (hz : |z.mid-desired ν y| ≤ B/10^27)
    (hl : |t.lo-y.lo| ≤ r.κ) (hu : |t.hi-y.hi| ≤ r.κ) : Across B ν z t := by
  have he : |t.len-y.len| ≤ 2*r.κ ∧ |y.mid-t.mid| ≤ r.κ := by
    simp only [Span.len,Span.mid,abs_le]
    constructor <;> constructor <;>
      linarith only [(abs_le.mp hl).1,(abs_le.mp hl).2,(abs_le.mp hu).1,(abs_le.mp hu).2]
  have h₁ : |ν*(t.len-y.len)| ≤ 2*r.κ := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hn.trans (by linarith only [r.tiny]))).trans he.1
  refine ⟨r.bp,r.tiny,hn,ht',ht,(r.short_slot hh).2,?_⟩
  rw [abs_le] at hz h₁
  rw [desired] at hz
  rw [desired,abs_le]
  constructor <;> linarith only [hz.1,hz.2,h₁.1,h₁.2,(abs_le.mp he.2).1,
    (abs_le.mp he.2).2,r.kt,r.bp]

end Rig

end
end Sorting.Pooling.Gear
