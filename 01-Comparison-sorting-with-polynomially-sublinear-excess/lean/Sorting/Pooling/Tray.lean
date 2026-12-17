module

public import Sorting.Reduction

@[expose] public section

/-!
# A uniform mesh for left endpoints and a logarithmic mesh for lengths
-/

namespace Sorting.Pooling
open Finset

noncomputable section

/-- At most (G+1)(J+1) interval types suffice. A cell has width w,
and successive length options have a ratio of 2^(1/X). -/
abbrev Tray (G J : ℕ) := Fin (G+1) × Fin (J+1)

namespace Tray
variable {G J : ℕ} {w X a D : ℝ}

def lo (v : Tray G J) (w : ℝ) : ℝ := v.1.val*w
def len (v : Tray G J) (w X : ℝ) : ℝ :=
  min (G*w - v.lo w) (w*(2:ℝ)^((v.2.val:ℝ)/X))

theorem lo_nn (v : Tray G J) (hw : 0 < w) : 0 ≤ v.lo w :=
  mul_nonneg (Nat.cast_nonneg _) hw.le

theorem inside (v : Tray G J) (w X : ℝ) : v.lo w + v.len w X ≤ G*w := by
  unfold len
  linarith only [min_le_left (G*w - v.lo w) (w*(2:ℝ)^((v.2.val:ℝ)/X))]

theorem len_le (v : Tray G J) (hw : 0 < w) (X : ℝ) : v.len w X ≤ G*w := by
  linarith only [v.lo_nn hw,v.inside w X]

def full (G J : ℕ) : Tray G J := (0,Fin.last J)

@[simp] theorem full_lo (G J : ℕ) (w : ℝ) : (full G J).lo w = 0 := by simp [full,lo]

theorem log_size (hw : 0 < w) (j : ℝ) : lg (w*(2:ℝ)^j) = lg w+j := by
  rw [lg,lg,Real.logb_mul hw.ne' (by positivity),Real.logb_rpow (by norm_num) (by norm_num)]

theorem full_len (hw : 0 < w) (hG : 0 < (G:ℝ)) (hx : 0 < X) (hj : X*lg G ≤ J) :
    (full G J).len w X = G*w := by
  rw [len,full_lo,sub_zero]
  apply min_eq_left
  apply (Real.logb_le_logb (by norm_num : (1:ℝ) < 2)
    (mul_pos hG hw) (by positivity)).mp
  change lg ((G:ℝ)*w) ≤ lg (w*(2:ℝ)^((J:ℝ)/X))
  rw [log_size hw,(show lg ((G:ℝ)*w) = lg G+lg w from Real.logb_mul hG.ne' hw.ne'),
    add_comm (lg G)]
  exact add_le_add le_rfl ((le_div_iff₀ hx).mpr (by rwa [mul_comm]))

theorem cover (hw : 0 < w) (hx : 1 ≤ X) (hj : X*lg G ≤ (J:ℝ))
    (ha : 0 ≤ a) (hD : X*w ≤ D) (h : a+D ≤ G*w) :
    ∃ v : Tray G J, v.lo w ≤ a ∧ a+D ≤ v.lo w + v.len w X ∧
        D ≤ v.len w X ∧ lg (v.len w X) ≤ lg D + 5/X := by
  have hp := zero_lt_one.trans_le hx
  have hd := (mul_pos hp hw).trans_le hD
  let i := ⌊a/w⌋₊
  have hi : (i:ℝ)*w ≤ a := (le_div_iff₀ hw).mp (Nat.floor_le (by positivity))
  have h' := (div_lt_iff₀ hw).mp (Nat.lt_floor_add_one (a/w))
  have ig : i ≤ G := Nat.cast_le.mp ((mul_le_mul_iff_of_pos_right hw).mp
    (by linarith only [hi,h,hd]))
  let E := a+D-i*w
  have hde : D ≤ E := by unfold E;linarith only [hi]
  have hep := hd.trans_le hde
  have hge : E/w ≤ G := (div_le_iff₀ hw).mpr
    ((sub_le_self _ (by positivity : (0:ℝ) ≤ (i:ℝ)*w)).trans h)
  have he1 : 1 ≤ E/w := (one_le_div hw).mpr
    ((le_mul_of_one_le_left hw.le hx).trans (hD.trans hde))
  let j := ⌈X*lg (E/w)⌉₊
  have jg : j ≤ J := Nat.ceil_le.mpr ((mul_le_mul_of_nonneg_left
    (lg_mono (by positivity) hge) hp.le).trans hj)
  let v : Tray G J := (⟨i,Nat.lt_succ_of_le ig⟩,⟨j,Nat.lt_succ_of_le jg⟩)
  have logj : lg (E/w) ≤ (j:ℝ)/X ∧ (j:ℝ)/X ≤ lg (E/w)+1/X := by
    constructor
    · rw [le_div_iff₀ hp,mul_comm]
      exact Nat.le_ceil _
    · rw [div_le_iff₀ hp,add_mul,div_mul_cancel₀ _ hp.ne']
      linarith only [show (j:ℝ) < X*lg (E/w)+1 from
        Nat.ceil_lt_add_one (mul_nonneg hp.le (lg_nonneg he1))]
  rw [show lg (E/w) = lg E-lg w from Real.logb_div hep.ne' hw.ne'] at logj
  have hv : E ≤ v.len w X := by
    apply le_min (by change a+D-i*w ≤ (G:ℝ)*w-i*w;linarith only [h])
    apply (Real.logb_le_logb (by norm_num : (1:ℝ) < 2) hep (by positivity)).mp
    change lg E ≤ lg (w*(2:ℝ)^((j:ℝ)/X))
    rw [log_size hw]
    linarith only [logj.1]
  refine ⟨v,hi,?_,hde.trans hv,?_⟩
  · change a+D ≤ (i:ℝ)*w + v.len w X
    unfold E at hv
    linarith only [hv]
  · apply le_trans (lg_mono (hep.trans_le hv) (min_le_right _ _))
    change lg (w*(2:ℝ)^((j:ℝ)/X)) ≤ _
    rw [log_size hw]
    have he : E ≤ D+2*w := by
      unfold E i
      linarith only [h',hw]
    have ht : 5/X = 4/X+1/X := by ring
    linarith only [lg_pad hd hep hp he hD,logj.2,ht]

end Tray

end
end Sorting.Pooling
