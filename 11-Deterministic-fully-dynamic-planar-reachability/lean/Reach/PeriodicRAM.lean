module
public import Reach.ScaleBound

@[expose] public section

/-! Compiler correctness for the exact OnlineAmortized target. The proof takes one fixed program pair for all sizes and all command sequences. -/
namespace Reach.Routine
open Word Model
variable {w s n t u i j k c a b p r D : Nat} {M N : Mem} {x y : Data} {d h : Term}
variable {o : Op n} {G : Graph n} {L : List (Fin n × Fin n)}

theorem linearize (D c k n : Nat)
    (v : t ≤ (D+450)*Alg.factor n (c+k)*(n+2)) :
    bound n 1 1 (coeff D c k) (c+k) t := by
  unfold bound
  simp only [Nat.pow_one]
  exact Nat.le_trans v (Nat.mul_le_mul_right _ (top_factor D c k n))

theorem Periodic.compile (q : Periodic a b) (sizes : ∀ n, records n) :
    OnlineAmortized a b := by
  obtain ⟨P,R,k,c,d,h,f,g⟩ := q
  let D := 13 + d.width + h.width
  have l : Limit D d h := by unfold D; constructor <;> omega
  refine ⟨f.den,(Word.init D d).code,(online D d h).code,coeff D c k,c+k,coeff_pos ..,?_⟩
  intro n
  obtain ⟨I,z⟩ := g n
  let w := coeff D c k * logScale n
  have v := f.upper D c n
  have m : FrameOK w D n c (P n) (R n) :=
    ⟨f.enough n,l.fixed,Nat.le_trans v.1 (wide_enough ..),
      words_fit _ _ _ _ (by unfold coeff; omega),sizes n⟩
  refine ⟨span D n c (P n) (R n),Inv w D n c (P n) (R n) I,allowance n c (R n),
    m.space.1,m.width,linearize D c k n v.1,f.time D c n,?_,?_⟩
  · intro L nd a
    obtain ⟨fit,t,M,e,b,h⟩ := z.initialized m l nd a
    exact ⟨fit,t,M,e,linearize D c k n (Nat.le_trans b v.2),h⟩
  exact fun _ _ _ _ u i r => z.transition m l i u r

end Reach.Routine
