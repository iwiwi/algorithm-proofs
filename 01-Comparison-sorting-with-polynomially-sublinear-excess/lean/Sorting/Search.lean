module

public import Sorting.Tilt

@[expose] public section

/-!
# Realising the two pivot searches by comparison trees
-/

namespace Sorting.Jitter
noncomputable section
open Finset

variable {Ω Q α : Type} {f : Ω → Q → Bool} {P : Ω → Prop} {X : Ω → ℝ}
  {s : Span} {k r i n K R : ℕ} {A a S g b U : ℝ} {D : ℕ → ℝ}

structure Fine (s : Span) (K : ℕ) (A a S : ℝ) (D : ℕ → ℝ)
    (i : ℕ) (t : Span) (d : ℕ) : Prop where
  valid : i < K
  inside : t.Inside s
  width : s.len ≤ 2*K*t.len
  low : node s K i - (6*A+1/K)*s.len ≤ t.lo
  high : t.hi ≤ node s K i + (6*A+1/K)*s.len
  charge : ((d:ℝ)+lg t.len-lg s.len)*Real.log 2 ≤
      -S*(node s K i - s.mid) + a*(D i - mean K D)

theorem fine_search (ht : Tiltable s K A a S D) (hk : K = 2^k)
    (cx : Cuts f P X) (hx : ∀ ω, P ω → s.Has (X ω)) :
    Game f P (fun ω (o : ℕ × Span) d => o.2.Has (X ω) ∧ Fine s K A a S D o.1 o.2 d) := by
  let F := tilt s K A a S D
  have h : Reward K F (6*A) := ht.reward
  let out i := if hi : i < K then
    (⟨edge s K F i, edge s K F (i+1),edge_width s h hi⟩ : Span) else s
  have he (ω) (hw : P ω) : edge s K F 0 ≤ X ω ∧ X ω ≤ edge s K F (2^k) := by
    rw [← hk,edge,edge,Reward.edge_last ht.count,Reward.edge_zero,zero_mul,one_mul,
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
  have h₂ := edge_control s h hi
  have heq : (k:ℝ)+lg (out i).len-lg s.len = lg ((K:ℝ)*Reward.mass K F i) := by
    have hp := sub_pos.mpr (h.strict hi)
    have hm : 0 < Reward.mass K F i := hp
    have hh : lg K = (k:ℝ) := by rw [hk,Nat.cast_pow,Nat.cast_ofNat,lg_two_pow]
    rw [hv,lg_mul hm s.pos,lg_mul h.cast_pos hm,hh];ring
  refine ⟨?_,hi,?_,h₁,?_,?_,?_⟩
  · simp only [out,dite_eq_left hi];exact ⟨hl,hu⟩
  · simp only [out,dite_eq_left hi]
    exact ⟨(edge_bounds s h hi.le).1,(edge_bounds s h hi).2⟩
  · simp only [out,dite_eq_left hi];exact h₂.1
  · simp only [out,dite_eq_left hi];exact h₂.2
  · rw [heq,← ht.cancel]
    exact mul_le_mul_of_nonneg_right (h.cost hi) (Real.log_pos (by norm_num)).le

open Lines

structure Coarse (R : ℕ) (g b U : ℝ) (u : Finset α) (p : α → ℝ)
    (s : Span) (d : ℕ) : Prop where
  inside : s.Within 1
  low : 1/3 ≤ (R:ℝ)*s.len
  high : (R:ℝ)*s.len ≤ 1/2
  cost : (d:ℝ)+lg s.len-lg U ≤ -(b*g^2) ∨
    ((d:ℝ)+lg s.len-lg U ≤ 2*(b*g^10) ∧ Near g u p ((R:ℝ)*s.mid))

variable {u : Finset α} {p : α → ℝ} {z : ℕ → ℝ}

theorem slot_search (hr : R = 2^r) (hg : 0 < g) (hb : 0 < b) (hU : 0 < U)
    (hw : Walk g (short g b U) (wide g b U) u p z) (hz : (R:ℝ)*U ≤ z R)
    (cx : Cuts f P X) (hx : ∀ ω, P ω → 0 ≤ X ω ∧ X ω ≤ U) :
    Game f P (fun ω (s : Span) d => s.Has (X ω) ∧ Coarse R g b U u p s d) := by
  have hp : 0 < (R:ℝ) := by rw [hr];positivity
  let e n := z n/R
  let out i : Span := ⟨e i,e (i+1),(div_lt_div_iff_of_pos_right hp).mpr
    (hw.strict (Nat.lt_succ_self i))⟩
  have he (ω) (hω : P ω) : e 0 ≤ X ω ∧ X ω ≤ e (2^r) := by
    unfold e
    rw [hw.start,zero_div,← hr,le_div_iff₀ hp,mul_comm (X ω)]
    exact ⟨(hx ω hω).1,(mul_le_mul_of_nonneg_left (hx ω hω).2 hp.le).trans hz⟩
  apply (cx.locate r _ he).ret (fun i _ => out i)
  intro ω _ i d ho
  obtain ⟨hi,hl,hu,hd⟩ := ho
  subst d
  rw [← hr] at hi
  have hlen : (R:ℝ)*(out i).len = z (i+1)-z i := by
    simp only [out,Span.len,e,← sub_div,mul_div_cancel₀ _ hp.ne']
  have hh : (2:ℝ)^r*(out i).len = z (i+1)-z i := by
    simpa only [hr,Nat.cast_pow,Nat.cast_ofNat] using hlen
  refine ⟨⟨hl,hu⟩,⟨?_,?_⟩,(hw.bounds i).1.trans hlen.ge,hlen.le.trans (hw.bounds i).2,?_⟩
  · exact div_nonneg (hw.start.ge.trans (hw.strict.monotone (Nat.zero_le i))) hp.le
  · apply (div_le_one hp).mpr
    have h' := Nat.cast_le (α := ℝ) |>.mpr hi
    linarith only [h',(hw.loc (i+1)).2,hp]
  · rcases hw.width i with h|⟨h,hn⟩
    · left
      apply cost_minus hU (out i).pos _ (by positivity)
      rw [hh,h,short,mul_comm]
    · right
      refine ⟨cost_plus hU (out i).pos ?_ (by positivity),?_⟩
      · rw [hh,h,wide,mul_comm]
      · have hm : (R:ℝ)*(out i).mid = z i + wide g b U/2 := by
          simp only [out,Span.mid,e,mul_div_assoc',mul_add,mul_div_cancel₀ _ hp.ne']
          linarith only [h]
        rw [hm];exact hn

end
end Sorting.Jitter
