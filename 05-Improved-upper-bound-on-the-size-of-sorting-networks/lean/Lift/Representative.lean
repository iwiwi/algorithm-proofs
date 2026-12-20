module

public import Lift.Third

/-! # Maximal representatives with prescribed preferences -/
@[expose] public section
namespace VariableTree
open DarbouxLog SubQuadraticSort SubtreeBudget SubtreeBudgetWords SubtreeBudgetTree SubtreeBudgetNet SubtreeBudgetPerm SubtreeBudgetSplit SubtreeBudgetComb SubtreeBudgetProb

namespace Profiles

variable {d m j : Nat}

/-- First maximize the third-layer score, then meet all reversible
preferences at the second layer. This order matters because the
opposite side controls which positions are blocked. -/
theorem representative
    {π σ : Shuffle (2*width (d+j) m)} {U V W Z : Top d m j}
    (hp : ValidTop (.fork π U V)) (hq : ValidTop (.fork σ W Z))
    {a b : Word (2*width (d+j) m)} (ho : Under a b) (p q : Word (width (d+j) m)) :
    ∃ x y, Under x y ∧
      outcome (.fork π U V) x = outcome (.fork π U V) a ∧
      outcome (.fork σ W Z) y = outcome (.fork σ W Z) b ∧
      Agrees (lowMask π x y) (first (x ∘ π)) p ∧
      Agrees (highMask σ x y) (first (y ∘ σ)) q ∧
      SafeLow π U V x y ∧ SafeHigh σ W Z x y := by
  let k := width (d+j) m
  let P := fun s : Word (2*k) × Word (2*k) =>
    Under s.1 s.2 ∧ outcome (.fork π U V) s.1=outcome (.fork π U V) a ∧
      outcome (.fork σ W Z) s.2=outcome (.fork σ W Z) b
  let f := fun s : Word (2*k) × Word (2*k) =>
    benefit π U V s.1 + benefit σ W Z s.2
  obtain ⟨⟨u,v⟩,⟨h,h₀,h₁⟩,hf⟩ := max_exists (P:=P) f (2*k+2*k)
    ⟨(a,b),ho,rfl,rfl⟩ (fun _ => Nat.add_le_add (benefit_le _ _ _ _) (benefit_le _ _ _ _))
  obtain ⟨x,y,hxy,hx,hy,hl,hr⟩ := compatible hp.1 hq.1 h p q
  have he₀ := (equal_out U V hx).symm.trans h₀
  have he₁ := (equal_out W Z hy).symm.trans h₁
  have hh : ∀ s, P s → f s ≤ f (x,y) := by
    intro s hs
    apply Nat.le_trans (hf s hs)
    dsimp only [f]; rw [equal_benefit U V hx,equal_benefit W Z hy]
    exact Nat.le_refl _
  refine ⟨x,y,hxy,he₀,he₁,hl,hr,safe_low hp hxy ?_,safe_high hq hxy ?_⟩
  · intro z hz he
    exact Nat.le_of_add_le_add_right (hh (z,y) ⟨hz,he.symm.trans he₀,he₁⟩)
  · intro z hz he
    exact Nat.le_of_add_le_add_left (hh (x,z) ⟨hz,he₀,he.symm.trans he₁⟩)

theorem Covers.change {α β : Type} {l : List α} {out : α → β} {f g : α → Rat}
    (hf : Covers l out f) (h : ∀ x, f x = g x) : Covers l out g := (funext h : f = g) ▸ hf

/-- The averaging lemma for three lists of independent preferred bits. -/
theorem three_preferences {a b c n : Nat} {β : Type} {out : Word n → β}
    (mask₀ bits₀ : Word n → Word a) (mask₁ bits₁ : Word n → Word b)
    (mask₂ bits₂ : Word n → Word c) (Q : Word n → Prop)
    (h : ∀ x p q r, ∃ y, out y=out x ∧ Agrees (mask₀ y) (bits₀ y) p ∧
      Agrees (mask₁ y) (bits₁ y) q ∧ Agrees (mask₂ y) (bits₂ y) r ∧ Q y) :
    Covers (allWords n) out
      (fun y => discount (mask₀ y) * (discount (mask₁ y) * (discount (mask₂ y) * ind (Q y)))) := by
  have hp : ∀ p q r, Covers (allWords n) out (fun y =>
      ind (Agrees (mask₀ y) (bits₀ y) p)*(ind (Agrees (mask₁ y) (bits₁ y) q)*
        (ind (Agrees (mask₂ y) (bits₂ y) r)*ind (Q y)))) := by
    intro p q r x
    obtain ⟨y,he,ha,hb,hc,hq⟩ := h x p q r
    apply Rat.le_trans _ (sum_single _ (mem_allWords y) (fun _ =>
      rat_mul_nonneg (ind_nn _) (rat_mul_nonneg (ind_nn _) (rat_mul_nonneg (ind_nn _)
        (rat_mul_nonneg (ind_nn _) (ind_nn _))))))
    rw [ind_of he,ind_of ha,ind_of hb,ind_of hc,ind_of hq]
    decide +kernel
  have hs : ∀ q r, Covers (allWords n) out (fun y =>
      discount (mask₀ y)*(ind (Agrees (mask₁ y) (bits₁ y) q)*
        (ind (Agrees (mask₂ y) (bits₂ y) r)*ind (Q y)))) :=
    fun q r => average mask₀ bits₀ (fun p => hp p q r)
  have ht : ∀ r, Covers (allWords n) out (fun y =>
      discount (mask₁ y)*(discount (mask₀ y)*
        (ind (Agrees (mask₂ y) (bits₂ y) r)*ind (Q y)))) := by
    intro r; apply average mask₁ bits₁
    intro q
    apply (hs q r).change
    intro y; grind
  have hu : Covers (allWords n) out (fun y =>
      discount (mask₂ y)*(discount (mask₁ y)*(discount (mask₀ y)*ind (Q y)))) := by
    apply average mask₂ bits₂
    intro r
    apply (ht r).change
    intro y; grind
  apply hu.change
  intro y; grind

end Profiles
end VariableTree
