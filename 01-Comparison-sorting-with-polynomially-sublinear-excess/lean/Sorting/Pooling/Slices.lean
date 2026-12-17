module

public import Sorting.Pooling.Reverse
public import Sorting.Search

@[expose] public section

/-!
# Ordinary binary subdivision with a separately chosen price for each bin
-/

namespace Sorting.Pooling
open Finset

noncomputable section


open Jitter (edge edge_bounds edge_width)
variable {Ω Q : Type} {f : Ω → Q → Bool} {P : Ω → Prop} {X : Ω → ℝ}
  {s : Span} {K k : ℕ} {F : ℕ → ℝ} {E : ℝ}

theorem subdivision (h : Reward K F E) (hk : K = 2^k)
    (cx : Cuts f P X) (hx : ∀ ω, P ω → s.Has (X ω)) :
    Game f P (fun ω (o : ℕ × Span) d =>
      o.2.Has (X ω) ∧ o.1 < K ∧ o.2.Inside s ∧ s.len ≤ 2*K*o.2.len ∧
      o.2.lo = edge s K F o.1 ∧ o.2.hi = edge s K F (o.1+1) ∧
      (d:ℝ)+lg o.2.len-lg s.len ≤ F o.1-mean K F) := by
  let out i := if hi : i < K then
    (⟨edge s K F i, edge s K F (i+1),edge_width s h hi⟩ : Span) else s
  have he (ω) (hw : P ω) : edge s K F 0 ≤ X ω ∧ X ω ≤ edge s K F (2^k) := by
    rw [← hk,edge,edge,Reward.edge_last h.count,Reward.edge_zero,zero_mul,one_mul,
      add_zero,s.end_eq]
    exact hx _ hw
  apply (cx.locate k _ he).ret (fun i _ => (i,out i))
  intro ω _ i d ho
  obtain ⟨hi,hl,hu,hd⟩ := ho
  subst d
  rw [← hk] at hi
  have hv : (out i).len = Reward.mass K F i * s.len := by
    simp only [out,dite_eq_left hi,Span.len,Reward.mass,edge,sub_mul]
    ring
  have h₁ : s.len ≤ 2*K*(out i).len := by
    rw [hv,← mul_assoc]
    apply le_mul_of_one_le_left s.pos.le
    rw [mul_comm]
    exact (div_le_iff₀ (mul_pos (by norm_num) h.cast_pos)).mp (h.mass_bounds hi).1
  have heq : (k:ℝ)+lg (out i).len-lg s.len = lg ((K:ℝ)*Reward.mass K F i) := by
    have hp := sub_pos.mpr (h.strict hi)
    have hm : 0 < Reward.mass K F i := hp
    have hh : lg K = (k:ℝ) := by rw [hk,Nat.cast_pow,Nat.cast_ofNat,lg_two_pow]
    rw [hv,lg_mul hm s.pos,lg_mul h.cast_pos hm,hh];ring
  refine ⟨?_,hi,?_,h₁,?_,?_,?_⟩
  · simp only [out,dite_eq_left hi];exact ⟨hl,hu⟩
  · simp only [out,dite_eq_left hi]
    exact ⟨(edge_bounds s h hi.le).1,(edge_bounds s h hi).2⟩
  · simp only [out,dite_eq_left hi]
  · simp only [out,dite_eq_left hi]
  · rw [heq]
    exact h.cost hi

theorem descend (h : Reward K F E) (hk : K = 2^k)
    (cx : Cuts f P X) (hx : ∀ ω, P ω → s.Has (X ω)) :
    Game f P (fun ω (o : ℕ × Span) d =>
      o.2.Has (X ω) ∧ o.1 < K ∧ o.2.Inside s ∧ s.len ≤ 2*K*o.2.len ∧
      o.2.lo = -edge s.rev K F (o.1+1) ∧ o.2.hi = -edge s.rev K F o.1 ∧
      (d:ℝ)+lg o.2.len-lg s.len ≤ F o.1-mean K F) := by
  apply (subdivision h hk cx.neg (fun ω hω => s.rev_has (hx ω hω))).ret
    (fun o _ => (o.1,o.2.rev))
  intro ω _ o d ho
  obtain ⟨hv,hi,hs,hw,hl,hh,hc⟩ := ho
  refine ⟨?_,hi,?_,?_,congrArg Neg.neg hh,congrArg Neg.neg hl,?_⟩
  · simpa using (o.2.rev_has hv : o.2.rev.Has (- - X ω))
  · simpa using hs.rev
  · simpa using hw
  · simpa using hc

end
end Sorting.Pooling
