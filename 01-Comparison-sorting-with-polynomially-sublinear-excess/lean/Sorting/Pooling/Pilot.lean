module

public import Sorting.Pooling.Pass

@[expose] public section

/-!
# Choosing one actual pivot before the next comparisons
-/

namespace Sorting.Pooling.Gear
open Finset

noncomputable section


open scoped Classical
open Fold
namespace Pass
variable {B h Z M σ : ℝ} {j : ℕ} {I Ω Q : Type} [DecidableEq I] (a : Pass B h Z M σ j)
  {x : Lot I (Label h j)} {u v : Finset I} {w : Label h (j+1) → ℝ}
  {g : I → Ω → ℝ} {P : Ω → Prop} {f : Ω → Q → Bool}
  {z : Span} {d : ℕ} {p : I}

theorem pilot (hx : a.process.Fits x) (c : Oracle f P g)
    (hz : ∀ i, Ready B (x.z i)) (hp : ∀ ω, P ω → Proper B g ω x.z)
    (hu : u ⊆ x.u) (hn : ¬a.stop x u v) (hw : ∀ i, In01 (w i)) :
    ∃ p ∈ v, (x.z p).lo = 0 ∧ Game f P
      (fun ω z d => z.Has (g p ω) ∧ a.path x p u w z d) := by
  obtain ⟨p,h₁,t,ht,_,h₂,⟨_,h₀⟩,h₃,h₄⟩ := a.available hx hu hn hw hz
  refine ⟨p,h₁,h₂,?_⟩
  have hh (ω) (hω : P ω) : 0 ≤ g p ω ∧ g p ω ≤ (x.z p).hi := by
    rw [←h₂]
    exact (hp ω hω p).2
  apply (High.search a.r.scale h₀ a.r.radix a.r.εp a.r.fast h₃ h₄ (c.cut p) hh).mono
    (fun _ h => h)
  intro ω _ z d ho
  obtain ⟨he,hs,hl,hu,hc⟩ := ho
  refine ⟨he,hs,hl,hu,?_⟩
  rcases hc with h|⟨h,i,hi,hh⟩
  · exact Or.inl h
  refine Or.inr ⟨h,i,ht hi,?_⟩
  rw [←mul_sub,abs_mul,abs_of_pos a.r.R_pos] at hh
  rw [abs_sub_comm]
  exact (mul_le_mul_iff_of_pos_left a.r.R_pos).mp
    (hh.trans (a.r.hit.trans_eq (mul_comm _ _)))

omit [DecidableEq I] in
theorem lg_fee {z : Span} (hz : z.lo = 0) (hb : 0 < B) : lg z.hi ≤ z.fee B theta := by
  have hp := Real.rpow_pos_of_pos (one_div_pos.mpr z.pos) theta
  apply le_trans _ (le_add_of_nonneg_right (mul_nonneg hb.le hp.le))
  rw [Span.len,hz,sub_zero]

def shortAct (p : I) (z : Span) (x : Lot I (Label h j)) : Act I (Label h (j+1)) :=
  ⟨∅,{p},fun _ => z,∅,fun i => a.s.next j (x.f i) (true,0)⟩

theorem short_ok {ω : Ω} (hp : p ∈ v) (hl : (x.z p).lo = 0) (hz : z.Within 1)
    (he : 4809/10000 ≤ (a.r.R:ℝ)*z.len) (hh : z.Has (g p ω))
    (hc : (d:ℝ)+lg z.len-lg (x.z p).hi ≤ -(a.r.b*a.r.G^2)) :
    a.process.Outcome x g u v w ω (a.shortAct p z x) d := by
  unfold shortAct
  have ht := ready_coarse a.r hz he
  refine ⟨empty_subset _,singleton_subset_iff.mpr hp,by simp,by simp [process],Subset.rfl,
    ?_,by simp,?_⟩
  · intro i hi
    simp only [empty_union,mem_singleton] at hi
    subst i
    exact ⟨ht.1,hh⟩
  · simp only [process,bill,empty_union,sum_singleton,sum_empty,card_empty,card_singleton,
      Nat.cast_zero,Nat.cast_one,mul_one,mul_zero,sub_zero,add_zero]
    linarith only [hc,lg_fee hl a.r.bp,ht.2,a.r.short]

end Pass

end
end Sorting.Pooling.Gear
