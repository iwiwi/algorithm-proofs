module

public import Sorting.Pooling.Ordinary

@[expose] public section

/-!
# Cumulative costs through both endpoint searches and the subdivision
-/

namespace Sorting.Pooling
open Finset

noncomputable section


open scoped Classical
open Fold Gear
namespace Program
variable {Z B M h σ C : ℝ} (q : Program Z B M h σ)
  {I Ω Q : Type} {f : Ω → Q → Bool} {g : I → Ω → ℝ} {P : Ω → Prop} {ω : Ω}
  {j d e : ℕ}

variable [Fintype I] [DecidableEq I] {v : Finset I}

theorem second_gain (hm : (Fintype.card I:ℝ) = M) {x : Lot I (Pt h)} {y : Lot I (Start h)}
    (hx : q.First v g ω x d)
    (hy : q.inner.pass.Done x g (q.inner.stop x) ω y e) : q.Second v g ω y (d+e) := by
  obtain ⟨hv,_,hx,hc⟩ := hx
  obtain ⟨u,_,hs,he⟩ := Process.charge_le (a := q.inner.pass) q.second hm hy
  refine ⟨q.retain hv hy.2.1 hy.1,hy.2.2.1,hy.2.2.2.1,?_⟩
  have ht := Lot.size_le q.mp.le q.s.base_cap hx
  have hu := q.earlyThin.left (x := x) (u := u) (by
    unfold Reverse.stop at hs
    rw [hs,card_empty,Nat.cast_zero,mul_zero];exact q.mp.le)
  have ha := mul_le_mul (add_le_add q.rate q.narrow) ht (Nat.cast_nonneg _)
    (by have := q.r.bp;positivity)
  have hh := mul_le_mul q.r.price_le hu (Nat.cast_nonneg _) q.r.bp.le
  dsimp only [Reverse.pass] at he
  rw [Nat.cast_add]
  linarith only [he,ha,hh,hc,q.pay]

def assemble (x : Lot I (Label h 0)) (v : Finset I) : Lot I (Label h 0) :=
  { x with v := v }

omit [DecidableEq I] in
theorem third_gain (hm : (Fintype.card I:ℝ) = M) {x : Lot I (Start h)} {y : Lot I (Label h 0)}
    (hx : q.Second v g ω x d)
    (hy : (q.parts.pass q.s q.r.ρ).Done x g Divide.stop ω y e) :
    q.Stage v.card 0 g ω (assemble y v) (d+e) := by
  obtain ⟨hv,_,hx,hc⟩ := hx
  obtain ⟨u,_,hs,he⟩ := Process.charge_le (a := q.parts.pass q.s q.r.ρ) q.third hm hy
  obtain ⟨hp,_,hd,hr⟩ := q.retain hv hy.2.1 hy.1
  refine ⟨hp,hd,⟨le_rfl,?_⟩,hy.2.2.1,hy.2.2.2.1,?_⟩
  · simp only [assemble,sub_self,sub_zero]
    exact hr
  · have ht := Lot.size_le q.mp.le q.s.second_cap hx
    unfold Divide.stop at hs
    dsimp only [Divide.pass] at he
    rw [hs,card_empty,Nat.cast_zero] at he
    simp only [assemble,credit,Nat.cast_add,Nat.cast_zero,sub_self,mul_zero,add_zero,Lot.counts]
    unfold Lot.counts at he hc
    have ha := mul_le_mul_of_nonneg_left ht
      (show 0 ≤ 50*theta*B by have := q.r.bp;unfold theta;positivity)
    unfold theta at he ha
    linarith only [he,hc,ha,q.pay]

end Program

end
end Sorting.Pooling
