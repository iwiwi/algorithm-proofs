module

public import Sorting.Chart
public import Sorting.Targets

@[expose] public section

/-!
# A finite array of desired pairs

A key is a point in a square grid of midpoint and length parameters.
The Boolean parameter is true for the short interval.
-/

namespace Sorting
noncomputable section
open Finset

abbrev Key := ℕ × ℕ

structure Layout where
  Q : ℕ
  R : ℕ
  b : ℝ
  T : ℝ
  rp : 0 < R
  large : 100000 ≤ R
  order : R ≤ Q
  bp : 0 < b
  small : b ≤ 1/1000
  mesh : 100000 ≤ (Q:ℝ)*b
  direct : Bool
  coarse : direct = false → b*R ≤ 1
  fine : direct = true → 128*R ≤ Q
  low : 1/2100 ≤ T
  high : T ≤ 1/1000

namespace Layout

variable (h : Layout)

def L := 20*h.Q
def P := 128*h.R
/-- The key coordinate being updated can use wider groups than the
coordinate which must stay fixed for the following operation. -/
def groups := 24*h.R
def w : ℝ := 1/(h.P:ℝ)
def e : ℝ := 1/(h.L:ℝ)
def keys := range h.Q ×ˢ range h.Q
def Active (s : Finset Key) : Prop := s ⊆ h.keys ∧ h.keys.card ≤ 10*s.card
def mid (x : Key) := 1/5 + (x.1:ℝ)/(100*h.Q)
def param (x : Key) := 7/4 + (x.2:ℝ)/(20*h.Q)
def len (a : Bool) (x : Key) :=
  h.T * (if a then h.param x else Match.longRatio h.b (h.param x))

/-- Direct requests have four times the original target length.
The two endpoint coordinates then give the final pair without a pivot. -/
def level : ℕ := if h.direct then 2 else 0
def target := h.T * 2^h.level
def V (a : Bool) (x : Key) :=
  h.mid x + (if h.direct then 2*h.len a x else 5*h.len a x/2)
def U (a : Bool) (x : Key) := h.mid x - (if h.direct then 2*h.len a x else 3*h.len a x/2)
def W (a dir : Bool) (x : Key) :=
  if dir then h.mid x + h.len a x/2 else h.mid x - h.len a x/2

theorem qp : 0 < h.Q := h.rp.trans_le h.order
theorem pp : 0 < h.P := Nat.mul_pos (by decide) h.rp
theorem groups_pos : 0 < h.groups := Nat.mul_pos (by decide) h.rp
theorem groups_bound : 1000000 ≤ (h.groups:ℝ) := by
  have := h.large
  exact_mod_cast (show 1000000 ≤ 24*h.R by omega)
theorem groups_width : 1/(h.groups:ℝ) ≤ 6*h.w := by
  have hp : 0 < (h.R:ℝ) := Nat.cast_pos.mpr h.rp
  rw [groups,w,P,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_mul,Nat.cast_ofNat,← mul_div_assoc,
    div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [hp]
theorem lp : 0 < h.L := Nat.mul_pos (by decide) h.qp
theorem tp : 0 < h.T := lt_of_lt_of_le (by norm_num) h.low
theorem wpos : 0 < h.w := one_div_pos.mpr (Nat.cast_pos.mpr h.pp)
theorem epos : 0 < h.e := one_div_pos.mpr (Nat.cast_pos.mpr h.lp)
theorem psub : (h.P:ℝ) ≤ h.Q := by
  by_cases hd : h.direct = false
  · apply (mul_le_mul_iff_of_pos_right h.bp).mp
    rw [P,Nat.cast_mul,Nat.cast_ofNat]
    linarith only [h.mesh,h.coarse hd,h.bp]
  · exact Nat.cast_le.mpr (h.fine (by simpa using hd))
theorem mesh_spacing : 10*h.P ≤ h.L :=
  Nat.mul_le_mul (by decide) (Nat.cast_le.mp h.psub)
theorem mesh_order : h.P ≤ h.L := by have := h.mesh_spacing;omega
theorem res : 100*h.R ≤ h.L := by
  exact (Nat.mul_le_mul_right h.R (by decide : 100 ≤ 128)).trans h.mesh_order
theorem ew : h.e ≤ h.w :=
  one_div_le_one_div_of_le (Nat.cast_pos.mpr h.pp) (Nat.cast_le.mpr h.mesh_order)
theorem w_eq : h.w = 1/(128*(h.R:ℝ)) := by rw [w,P,Nat.cast_mul,Nat.cast_ofNat]
theorem wlim : h.w ≤ 1/1000000 := by
  rw [w_eq]
  have ht : 100000 ≤ (h.R:ℝ) := by exact_mod_cast h.large
  exact one_div_le_one_div_of_le (by norm_num) (by linarith only [ht])
theorem ewiden : h.e ≤ h.b/2000000 := by
  rw [e,L,Nat.cast_mul,Nat.cast_ofNat,div_le_div_iff₀
    (mul_pos (by norm_num) (Nat.cast_pos.mpr h.qp)) (by norm_num)]
  linarith only [h.mesh]
theorem bw (hd : h.direct = false) : h.b/1000 ≤ h.w := by
  rw [w_eq,le_div_iff₀ (mul_pos (by norm_num) (Nat.cast_pos.mpr h.rp))]
  linarith only [h.coarse hd]
theorem key_count : h.keys.card = h.Q^2 := by simp [keys,pow_two]

variable {x y : Key}

theorem mid_range (hx : x ∈ h.keys) : 1/5 ≤ h.mid x ∧ h.mid x ≤ 21/100 := by
  have hp : 0 < (h.Q:ℝ) := Nat.cast_pos.mpr h.qp
  have hh := Nat.cast_lt (α := ℝ) |>.mpr (mem_range.mp (mem_product.mp hx).1)
  unfold mid
  refine ⟨le_add_of_nonneg_right (by positivity),?_⟩
  rw [← le_sub_iff_add_le',div_le_iff₀ (by positivity)]
  linarith only [hh]

theorem param_range (hx : x ∈ h.keys) : 7/4 ≤ h.param x ∧ h.param x ≤ 9/5 := by
  have hp : 0 < (h.Q:ℝ) := Nat.cast_pos.mpr h.qp
  have hh := Nat.cast_lt (α := ℝ) |>.mpr (mem_range.mp (mem_product.mp hx).2)
  unfold param
  refine ⟨le_add_of_nonneg_right (by positivity),?_⟩
  rw [← le_sub_iff_add_le',div_le_iff₀ (by positivity)]
  linarith only [hh]

theorem curve (hx : x ∈ h.keys) : Match.Target h.b h.T (h.len true x) (h.len false x) :=
  Match.target_curve h.tp h.bp h.small (h.param_range hx).1 (h.param_range hx).2

theorem lengths (a : Bool) (hx : x ∈ h.keys) :
    1/1250 ≤ h.len a x ∧ h.len a x ≤ 9/1000 := by
  have he := h.curve hx
  cases a <;> constructor <;> linarith only [he.dmin,he.dmax,he.wmin,he.wmax,h.low,h.high]

theorem peak (a : Bool) (hx : x ∈ h.keys) :
    1/5 ≤ h.V a x ∧ h.V a x ≤ 24/100 := by
  unfold V
  split <;> constructor <;> linarith only [(h.mid_range hx).1,(h.mid_range hx).2,
    (h.lengths a hx).1,(h.lengths a hx).2]
theorem foot (a : Bool) (hx : x ∈ h.keys) :
    18/100 ≤ h.U a x ∧ h.U a x ≤ 22/100 := by
  unfold U
  split <;> constructor <;> linarith only [(h.mid_range hx).1,(h.mid_range hx).2,
    (h.lengths a hx).1,(h.lengths a hx).2]
theorem ends (a dir : Bool) (hx : x ∈ h.keys) :
    18/100 ≤ h.W a dir x ∧ h.W a dir x ≤ 22/100 := by
  unfold W
  split <;> constructor <;> linarith only [(h.mid_range hx).1,(h.mid_range hx).2,
    (h.lengths a hx).1,(h.lengths a hx).2]

theorem W₁ (hd : h.direct = false) (a : Bool) (x : Key) : h.W a true x = (h.U a x + h.V a x)/2 := by
  simp only [W,U,V,hd,ite_true,Bool.false_eq_true,ite_false];ring
theorem W₂ (hd : h.direct = false) (a : Bool) (x : Key) : h.W a false x = (h.U a x + h.W a true x)/2 := by
  simp only [W,U,hd,ite_true,Bool.false_eq_true,ite_false];ring
theorem U_eq (hd : h.direct = false) (a : Bool) (x : Key) : h.U a x = 2*h.W a false x - h.W a true x := by
  rw [h.W₂ hd];ring
theorem VU (a : Bool) (x : Key) : h.V a x - h.U a x = 4*h.len a x := by
  unfold U V;split <;> ring
theorem WU (hd : h.direct = false) (a : Bool) (x : Key) : h.W a true x - h.U a x = 2*h.len a x := by
  rw [h.W₁ hd];linarith only [h.VU a x]

end Layout
end
end Sorting
