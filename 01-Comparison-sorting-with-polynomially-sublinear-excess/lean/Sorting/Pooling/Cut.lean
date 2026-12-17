module

public import Sorting.Pooling.Logs

@[expose] public section

/-!
# Two successive quantile cuts with the bias measured in bits
-/

namespace Sorting.Pooling
open Box
noncomputable section
variable {Ω Q : Type} {f : Ω → Q → Bool} {P : Ω → Prop}
  {x y : Ω → ℝ} {A : Box} {v : ℝ}

theorem precise (cx : Cuts f P x) (cy : Cuts f P y) (hP : ∀ ω, P ω → A.Has (x ω) (y ω))
    (hv : 0 < v) (hv' : v ≤ 1/7) :
    Game f P (fun ω (B : Box) d => B.Has (x ω) (y ω) ∧ A.Retain B 25 ∧ d ≤ 2 ∧
      ((d:ℝ) + lg B.area - lg A.area ≤ -v ∨
        ((d:ℝ) + lg B.area - lg A.area ≤ 3*v ∧ B.Separate))) := by
  have h₁ := mul_pos ln_positive hv
  have h₂ : Real.log 2*v ≤ 1/10 := by
    linarith only [mul_le_mul_of_nonneg_right log_two hv.le, hv']
  have hp := ln_positive
  have hfail (B : Box) (d : ℕ) (h : logCost d A.area B.area ≤ -(Real.log 2*v)) :
      (d:ℝ) + lg B.area - lg A.area ≤ -v := by
    rw [logCost_bits,div_le_iff₀ hp]
    linarith only [h]
  apply (trial cx hP h₁ (by linarith)).bind
  intro B d
  by_cases h : logCost d A.area B.area ≤ -(Real.log 2*v)
  · apply Game.done B
    intro ω hw
    exact ⟨hw.2.1,hw.2.2.1.mono (by norm_num),by have := hw.2.2.2.1;omega,Or.inl (hfail B d h)⟩
  have hv2 : 0 < 2*(Real.log 2*v) := by positivity
  apply Game.mono (trial_y (cy.restrict (fun _ h => h.1))
    (A := B) (x := x) (fun _ h => h.2.1) hv2 (by linarith)) (fun _ h => h)
  intro ω hω C e hc
  obtain ⟨_,_,hr,hd,he⟩ := hω
  obtain ⟨hmem,hw,hk,ha⟩ := hc
  obtain ⟨hcost,_,_,_,hkey⟩ := he.resolve_left h
  refine ⟨hmem,(hr.trans hw (by norm_num)).mono (by norm_num),by omega,?_⟩
  rcases ha with h'|⟨h',hc',hl'⟩
  · left
    apply hfail
    rw [logCost_add d e A.area B.area C.area]
    linarith
  · right
    constructor
    · rw [logCost_bits,div_le_iff₀ hp,logCost_add d e A.area B.area C.area]
      linarith only [hcost,h']
    · have hx := hw.sub.1
      unfold wy at hc' hkey
      exact (show C.yu ≤ C.xl by linarith only [hx,hc',hl',hkey])

end
end Sorting.Pooling
