module

public import Sorting.Refine

@[expose] public section

/-!
# The adjacent-rank averaging identity, on finite grids

Write P_r for averaging after multiplying by a uniform grid point
raised to the power 1 / 2^r. Then P_{r+1}(I+P_r)/2 approaches P_r.
Group the n² outer indices into the layers [i²,(i+1)²). An index
contributes one term at the layer boundary and one in its prefix.
This is the identity obtained by sorting two independent draws.
-/

namespace Sorting.Tourney
noncomputable section
open Finset

def blend (n r : ℕ) (F : ℝ → ℝ) (x : ℝ) :=
  (F x + diffuse n r F x)/2

namespace Triangle
variable {r n i k : ℕ} {F : ℝ → ℝ} {L : ℝ}

theorem unit_avg (h : TestFn F L) (hn : 0 < n) (r : ℕ) :
    TestFn (blend n r F) L := by
  have g := h.diff hn r
  refine ⟨h.nn,fun x hx => ?_,fun x y hx hy => ?_⟩
  · unfold blend
    constructor <;> linarith only [(h.unit x hx).1,(h.unit x hx).2,
      (g.unit x hx).1,(g.unit x hx).2]
  · unfold blend
    rw [abs_le]
    obtain ⟨h₁,h₂⟩ := abs_le.mp (h.lip x y hx hy)
    obtain ⟨h₃,h₄⟩ := abs_le.mp (g.lip x y hx hy)
    constructor <;> linarith only [h₁,h₂,h₃,h₄]

theorem corner (r n i : ℕ) : rootAt (r+1) (n*n) (i*i) = rootAt r n i := by
  have hp := rootAt_nn r n i
  rw [← rad_pow (r+1) hp,size_succ,pow_mul,rootAt_pow]
  unfold rootAt step
  push_cast
  rw [pow_two,div_mul_div_comm]

theorem inside (r n : ℕ) (hk : k < i+i+1) :
    rootAt r n i ≤ rootAt (r+1) (n*n) (i*i+k) ∧
      rootAt (r+1) (n*n) (i*i+k) ≤ rootAt r n (i+1) := by
  rw [← corner r n i,← corner r n (i+1)]
  refine ⟨rootAt_mono _ _ (Nat.le_add_right _ _),rootAt_mono _ _ ?_⟩
  rw [show (i+1)*(i+1) = i*i + (i+i+1) by ring]
  exact Nat.add_le_add_left hk.le _

theorem block (h : TestFn F L) (hn : 0 < n) (hi : i < n) (r : ℕ) :
    (i:ℝ)*F (rootAt r n i) + ∑ j ∈ range i, F (rootAt r n j) ≤
      (∑ k ∈ range (i+i+1), blend n r F (rootAt (r+1) (n*n) (i*i+k))) +
       2*L + 2*n*(L*(rootAt r n (i+1)-rootAt r n i)) := by
  let u := rootAt r n i
  let v := rootAt r n (i+1)
  let G := blend n r F
  let f k := G (rootAt (r+1) (n*n) (i*i+k))
  have hu := rootAt_mem r hn hi.le
  have hv := rootAt_mem r hn hi
  have hg := unit_avg h hn r
  have hs : ∑ _k ∈ range (i+i+1), (G u - L*(v-u)) ≤ ∑ k ∈ range (i+i+1), f k := by
    apply sum_le_sum
    intro k hk
    obtain ⟨h₁,h₂⟩ := inside r n (mem_range.mp hk)
    have ht := hg.lip _ _ hu (show In01 _ from ⟨(rootAt_nn _ _ _),h₂.trans hv.2⟩)
    rw [abs_of_nonpos (sub_nonpos.mpr h₁)] at ht
    have hx := mul_le_mul_of_nonneg_left h₂ h.nn
    unfold v u G f
    linarith only [(abs_le.mp ht).2,hx]
  rw [sum_const,nsmul_eq_mul,card_range] at hs
  push_cast at hs
  have hh : (i:ℝ)+i+1 ≤ 2*n := by exact_mod_cast (show i+i+1 ≤ 2*n by omega)
  have he := mul_le_mul_of_nonneg_right hh (mul_nonneg h.nn
    (sub_nonneg.mpr (show u ≤ v from rootAt_mono _ _ (Nat.le_succ i))))
  change (i:ℝ)*F u + _ ≤ (∑ k ∈ range (i+i+1), f k) + 2*L + 2*n*(L*(v-u))
  have hp : ∑ j ∈ range i, F (rootAt r n j) ≤ (i:ℝ)*diffuse n r F u + 2*L :=
    prefix_le h hn hi.le r
  have hu' : 0 ≤ G u := (hg.unit _ hu).1
  have hx : G u = (F u+diffuse n r F u)/2 := rfl
  linarith only [he,hp,hs,hu',congrArg (fun x : ℝ => (i:ℝ)*x) hx]

theorem layers (n : ℕ) (f : ℕ → ℝ) :
    (∑ i ∈ range n, ∑ k ∈ range (i+i+1), f (i*i+k)) = ∑ j ∈ range (n*n), f j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show (n+1)*(n+1) = n*n+(n+n+1) by ring,sum_range_succ,ih,sum_range_add f (n*n) (n+n+1)]

theorem stairs (n : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ range n, ((i:ℝ) * f i + ∑ j ∈ range i, f j) =
      ((n:ℝ)-1) * (∑ j ∈ range n, f j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih,sum_range_succ,Nat.cast_succ]
    ring

theorem block_sum (h : TestFn F L) (hn : 0 < n) (r : ℕ) :
    ((n:ℝ)-1) * (∑ j ∈ range n, F (rootAt r n j)) ≤
      (∑ j ∈ range (n*n), blend n r F (rootAt (r+1) (n*n) j)) + 4*n*L := by
  have hs := sum_le_sum (s := range n) fun i hi => block h hn (mem_range.mp hi) r
  rw [stairs n (fun i => F (rootAt r n i)),sum_add_distrib,sum_add_distrib,
    layers n (fun k => blend n r F (rootAt (r+1) (n*n) k)),sum_const,nsmul_eq_mul,
    card_range,← mul_sum,← mul_sum,sum_range_sub] at hs
  have hd := (sub_le_self (rootAt r n n) (rootAt_nn r n 0)).trans
    (rootAt_mem r hn le_rfl).2
  linarith only [hs,mul_le_mul_of_nonneg_left hd
    (mul_nonneg (Nat.cast_nonneg (α := ℝ) n) h.nn)]

theorem front (n r : ℕ) (F : ℝ → ℝ) :
    diffuse n r F 1 = mean n (fun i => F (rootAt r n i)) := by simp [diffuse]

theorem balance (h : TestFn F L) (hn : 0 < n) (r : ℕ) :
    diffuse n r F 1 ≤ diffuse n (r+1) (blend n r F) 1 + (5*L+1)/n := by
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hb : diffuse n r F 1 ≤ 1 := ((h.diff hn r).unit 1 ⟨zero_le_one,le_rfl⟩).2
  have hr := (abs_le.mp (refine_diffuse (unit_avg h hn r)
    (show In01 1 from ⟨zero_le_one,le_rfl⟩) hn hn (r+1))).2
  have hh : (n:ℝ) * ((n:ℝ)-1) * diffuse n r F 1 ≤
      (n:ℝ)*n*diffuse (n*n) (r+1) (blend n r F) 1 + 4*n*L := by
    rw [front,front,mean,mean,Nat.cast_mul,mul_div_cancel₀ _ (by positivity : (n:ℝ)*n ≠ 0),
      mul_comm (n:ℝ) (_-1),mul_assoc,mul_div_cancel₀ _ hp.ne']
    exact block_sum h hn r
  have hc : (n:ℝ)*diffuse n r F 1 ≤
      (n:ℝ)*diffuse (n*n) (r+1) (blend n r F) 1 + 4*L+1 := by
    apply (mul_le_mul_iff_of_pos_left hp).mp
    linarith only [hh,mul_le_mul_of_nonneg_left hb hp.le]
  rw [le_div_iff₀ hp] at hr
  rw [← sub_le_iff_le_add',le_div_iff₀ hp]
  linarith only [hc,hr]

end Triangle
end
end Sorting.Tourney
