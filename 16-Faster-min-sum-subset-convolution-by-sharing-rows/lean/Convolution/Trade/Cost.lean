module

public import Convolution.Trade.Powers
public import Convolution.Trade.Pipeline
public import Convolution.Ultra.Joint

@[expose] public section
set_option autoImplicit false

/-! Every leaf computes the convolution of two encoded blocks. Discard
the local witnesses after charging them. The global least witnesses are
already encoded in the returned values and survive all pointwise minima. -/

namespace MSSC.Trade

def program := Schedule.seq precisionWitness (.localRun (.atom .fst))

def factor (e n : Nat) := 128*(n+2)^2 + ((n+2)^e+96)
def scale (e n b : Nat) := factor e n * (b+1)

theorem scan {j n : Nat} (hj : j ≤ n) (e b : Nat) :
    scanCost j b ≤ scale e n b * 2^j := by
  have h : 128*(j+2)^2 ≤ factor e n :=
    Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)) (Nat.le_add_right ..)
  exact Nat.le_trans (Nat.le_of_eq (by unfold scanCost; ac_rfl))
    (Nat.mul_le_mul_right (2^j) (Nat.mul_le_mul_right (b+1) h))

theorem scale_bound {x : Nat} (hx : 200000000 ≤ x) (m b : Nat) :
    Ultra.scale x m b ≤ x^m/100000000^m+1 := by
  unfold Ultra.scale
  split
  · apply Nat.le_succ_of_le
    apply (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide))).mpr
    rw [← Nat.mul_pow]
    exact Nat.pow_le_pow_left hx _
  · exact Nat.le_refl _

theorem charge {m n b e a r x : Nat} (hn : m ≤ n)
    (hx : 2^m ≤ x) (hr : r ≤ 32*x) (ha : r*a ≤ (m+2)^e*((b+1)*x)) :
    scanCost m b+r*(a+2+1) ≤ scale e n b*x := by
  have c₀ : scanCost m b ≤ 128*(n+2)^2*((b+1)*x) := by
    have u : 128*(m+2)^2 ≤ 128*(n+2)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    exact Nat.le_trans (Nat.le_of_eq (by unfold scanCost; ac_rfl))
      (Nat.mul_le_mul u (Nat.mul_le_mul_left (b+1) hx))
  have c₁ := Nat.le_trans ha
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.add_le_add_right hn 2) e))
  have c₂ : r*3 ≤ 96*((b+1)*x) := by
    apply Nat.le_trans _ (Nat.mul_le_mul_left 96 (Nat.le_mul_of_pos_left x (Nat.succ_pos b)))
    omega
  rw [scale,factor,Nat.mul_assoc _ (b+1),Nat.add_mul,Nat.add_mul ((n+2)^e),
    Nat.add_assoc a 2 1,Nat.mul_add r]
  exact Nat.add_le_add c₀ (Nat.add_le_add c₁ c₂)

theorem solved :
    ∃ e, ∀ (m n d b : Nat) (f g : List Int), m+d ≤ n →
      BlockFits (m+d) b f → BlockFits (m+d) b g →
      Halves.Solved program m d b (scale e n b) (rate m+1) (2^n+(peak m+1)) f g := by
  obtain ⟨e,he⟩ := precision_correct
  refine ⟨e,?_⟩
  intro m n d b f g hn hf hg
  refine Halves.combine hn (fun _ h => scan h e b) (Nat.le_succ_of_le (cube_le_rate _))
    (Nat.le_add_right ..) ?_ hf hg
  intro u v hu hv
  obtain ⟨h,w,a,hc,_,hw,ht,hs,_⟩ := he m b u v hu.1 hv.1 hu.2 hv.2
  have hfst : Time (.atom .fst) (.pair (array h) (array w)) (array h) 2 :=
    .atom .fst (Nat.le_refl _)
  have hp := Allowance.seq hw (.localRun hfst hfst.space) (Nat.le_refl _)
  have hmn : m ≤ n := by omega
  have h₁ := charge hmn (Ultra.cube_scale (by decide : 200000000 ≤ 280873500) m b)
    (Ultra.time_scale m b) (Nat.le_trans (Nat.le_add_right ..) ht)
  have h₂ := charge hmn (Ultra.cube_scale (by decide : 200000000 ≤ 257998900) m b)
    (Ultra.space_scale m b) (Nat.le_trans (Nat.le_add_right ..) hs)
  refine ⟨h,_,_,hc,.leaf hu hv (hc.fits hu hv) hp,?_,?_⟩
  · simp only [Nat.zero_add,Nat.pow_zero,Nat.one_mul]
    exact Nat.le_trans h₁ (Nat.mul_le_mul_left _ (scale_bound (by decide : 200000000 ≤ 280873500) m b))
  · rw [Nat.one_mul]
    exact Nat.le_trans h₂ (Nat.mul_le_mul_left _ (Nat.le_trans
      (scale_bound (by decide : 200000000 ≤ 257998900) m b) (Nat.le_add_left ..)))

end MSSC.Trade
