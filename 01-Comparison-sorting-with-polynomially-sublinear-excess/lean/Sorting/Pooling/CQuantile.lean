module

public import Sorting.Quantile
public import Sorting.Pooling.CWidth

@[expose] public section

/-!
# Adaptive bin search at the new resolution
-/

namespace Sorting.Crown
open Tourney (Band size)
open Finset

noncomputable section

variable {A : Band} {j : ℕ} {E : ℝ} {F : ℕ → ℝ}

theorem strip_game {Ω Q : Type} {f : Ω → Q → Bool} {P : Ω → Prop} {X Y : Ω → ℝ}
    (cy : Cuts f P Y) (hP : ∀ ω, P ω → A.triangle.Has (X ω) (Y ω))
    (h : Reward (bins j) F E) :
    Game f P (fun ω (out : ℕ × Box) d => let i := out.1; let U := out.2;
      i < bins j ∧ d = bits j ∧ U.Has (X ω) (Y ω) ∧ U.Inside A.triangle ∧
      U.xu = A.hi ∧ U.xl = max A.lo U.yl ∧
      U.yl = A.quant (Reward.edge (bins j) F i) ∧
      U.yu = A.quant (Reward.edge (bins j) F (i+1)) ∧
      U.area = Reward.mass (bins j) F i * A.triangle.area) := by
  let p := Reward.edge (bins j) F
  let edge (i : ℕ) := A.quant (p i)
  have h₀ : edge 0 = 0 := by simp [edge,p]
  have h₁ : edge (2^bits j) = A.hi := by
    change A.quant (Reward.edge (bins j) F (bins j)) = A.hi
    rw [Reward.edge_last h.count,A.quant_one]
  have hbound (ω : Ω) (hω : P ω) : edge 0 ≤ Y ω ∧ Y ω ≤ edge (2^bits j) := by
    rw [h₀,h₁];exact ⟨(hP ω hω).2.2.1,(hP ω hω).2.2.2.1⟩
  have specs (i) (hi : i ≤ bins j) :=
    A.quant_spec (h.edge_bounds hi).1 (h.edge_bounds hi).2
  have he (i) (hi : i < bins j) : edge i < edge (i+1) :=
    A.quant_lt (h.edge_bounds hi.le).1 (h.edge_bounds hi).2 (h.strict hi)
  let cut (i : ℕ) : Box := if hi : i < bins j then
      A.strip (edge i) (edge (i+1)) (specs i hi.le).1.1 (he i hi) (specs (i+1) hi).1.2
    else A.triangle
  apply (cy.locate (bits j) edge hbound).ret (fun i _ => (i,cut i))
  intro ω hω i d ho
  obtain ⟨hi,hl,hu,hd⟩ := ho
  change i < bins j at hi
  dsimp only [cut]
  rw [dite_eq_left hi]
  refine ⟨hi,hd,A.strip_has (hP ω hω) hl hu,A.strip_sub,rfl,rfl,rfl,rfl,?_⟩
  rw [Band.strip_area,(specs (i+1) hi).2,(specs i hi.le).2,Reward.mass,sub_mul]

end
end Sorting.Crown
