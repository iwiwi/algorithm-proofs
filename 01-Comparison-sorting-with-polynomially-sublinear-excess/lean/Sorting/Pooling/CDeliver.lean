module

public import Sorting.Pooling.CEnvelope

@[expose] public section

/-!
# Endpoint requests with a quantitative tolerance
-/

namespace Sorting.Crown
open Tourney
open Finset

noncomputable section


open Tourney (TestFn size)
open Pooling (Ready theta)
variable {A : Type} {N B L a δ : ℝ} {J : ℕ} {r : Request A N} {w : A → ℝ}

def error (B a : ℝ) := fund B + 33/10^6*a

structure Fits (r : Request A N) (B L a δ : ℝ) (J : ℕ) : Prop where
  hs : Config B L
  hj : 1 ≤ J
  pos : 0 < a
  bound : a*(size J:ℝ) ≤ 1/4
  dp : 0 < δ
  lip : 1/δ ≤ (size (2*J+20):ℝ)
  large : reach a J ≤ δ
  input : |L-N| ≤ δ
  narrow : ∀ i ∈ r.s, 2*(r.hi i-r.lo i) ≤ δ*N
  low : ∀ i ∈ r.s, floorWidth B + 2*δ ≤ r.lo i

namespace Fits
variable (h : Fits r B L a δ J)
include h

theorem inside {i : A} (hi : i ∈ r.s) {x : ℝ} (he : seen (r.lo i) (r.hi i) (scaled N x)) :
    |x-2*r.lo i/N| ≤ δ := by
  have hp := r.np
  rw [sub_div' hp.ne']
  have h₁ := he.1
  have h₂ := he.2
  unfold scaled at h₁ h₂
  rw [abs_div,abs_of_pos hp,div_le_iff₀ hp,abs_le]
  constructor <;> linarith only [h₁,h₂,h.narrow i hi,mul_pos h.dp hp]

theorem force {i : A} (hi : i ∈ r.s) {x : ℝ} (_hx : In01 x)
    (hh : |x-2*r.lo i/N| ≤ δ+1/(1/δ))
    {s : Span} (hz : s.lo = 0) (he : |2*s.hi-L*x| ≤ reach a J) :
    s.pad L (floorWidth B) = s ∧ |s.hi-r.lo i| ≤ 2*δ := by
  let t := 2*r.lo i/N
  have ht : In01 t := by
    have ho := r.ok i hi
    exact ⟨div_nonneg (mul_nonneg (by norm_num) ho.lo) r.np.le,
      (div_le_one r.np).mpr (by linarith only [ho.ord,ho.hi])⟩
  rw [one_div,one_div,inv_inv] at hh
  have h₁ := mul_le_mul_of_nonneg_left hh h.hs.lp.le
  have h₂ := mul_le_mul_of_nonneg_left h.input ht.1
  have h₃ : N*t = 2*r.lo i := mul_div_cancel₀ _ r.np.ne'
  have h₄ : |s.hi-r.lo i| ≤ 2*δ := by
    have ha := (abs_le.mp (show |L*(x-t)| ≤ δ+δ by
      rw [abs_mul,abs_of_pos h.hs.lp]
      exact h₁.trans (mul_le_of_le_one_left (add_nonneg h.dp.le h.dp.le) h.hs.hi)))
    have hb := (abs_le.mp (show |t*(L-N)| ≤ δ by
      rw [abs_mul,abs_of_nonneg ht.1]
      exact h₂.trans (mul_le_of_le_one_left h.dp.le ht.2)))
    rw [abs_le]
    constructor <;> linarith only [ha.1,ha.2,hb.1,hb.2,h₃,(abs_le.mp he).1,(abs_le.mp he).2,h.large]
  exact ⟨Span.pad_eq (by rw [Span.len,hz];linarith only [(abs_le.mp h₄).1,h.low i hi]),h₄⟩

theorem offer (hw : ∀ i ∈ r.s, In01 (w i)) {pay : Span → ℝ} (hn : ∀ s, 0 ≤ pay s)
    (hh : ∀ i ∈ r.s, ∀ s : Span, s.lo = 0 → |s.hi-r.lo i| ≤ 2*δ → w i ≤ pay s) :
    ∃ F, TestFn F (1/δ) ∧ Demand J pay L a B F ∧
      (∑ i ∈ r.s, r.mass i*w i) ≤ value J F 1 + 33/10^6 := by
  obtain ⟨F,hf,hg,hv⟩ := envelope (one_div_pos.mpr h.dp) δ (fun i => 2*r.lo i/N) hw
  have hc : r.Covers w F := fun x _ i hi hi' => hg x i hi (h.inside hi hi')
  refine ⟨F,hf,⟨hn,?_⟩,r.charge hw hc hf h.hj h.lip⟩
  intro x hx s hs h'
  rcases le_or_gt (F x) 0 with h₀|h₀
  · exact h₀.trans (hn _)
  obtain ⟨i,hi,he,hm⟩ := hv x h₀
  obtain ⟨hh',ht⟩ := h.force hi hx he hs h'
  rw [hh']
  exact hm.trans (hh i hi s hs ht)

end Fits

theorem deliver {Ω Q I : Type} [DecidableEq I] {f : Ω → Q → Bool} {P : Ω → Prop}
    {g : I → Ω → ℝ} {u : Finset I}
    (h : Fits r B L a δ J) (c : Oracle f P g) (hc : u.card = size J)
    (hu : ∀ ω, P ω → ∀ i ∈ u, 0 ≤ g i ω ∧ g i ω ≤ L)
    (hw : ∀ i ∈ r.s, In01 (w i)) {pay : Span → ℝ} (hn : ∀ s, 0 ≤ pay s)
    (hh : ∀ i ∈ r.s, ∀ s : Span, s.lo = 0 → |s.hi-r.lo i| ≤ 2*δ → w i ≤ pay s) :
    Game f P (fun ω (z : I → Span) d =>
      (∀ i ∈ u, (z i).Within L ∧ Ready B (z i) ∧ (z i).Has (g i ω)) ∧
      (d:ℝ)+(∑ i ∈ u, ((z i).fee B theta - fee B L)) ≤
        u.card*error B a + a*((∑ i ∈ u, pay (z i))-u.card*(∑ i ∈ r.s, r.mass i*w i))) := by
  obtain ⟨F,hf,hd,hv⟩ := h.offer hw hn hh
  apply (supply c hc hu h.hs h.hj h.pos h.bound hd hf).mono (fun _ h => h)
  intro ω _ z d hz
  refine ⟨hz.1,?_⟩
  have ht := hz.2
  simp only [standard,sum_sub_distrib,←mul_sum] at ht
  rw [hc,error,sum_sub_distrib]
  linarith only [ht,mul_le_mul_of_nonneg_left hv
    (mul_nonneg h.pos.le (Nat.cast_nonneg (α := ℝ) (size J)))]

end
end Sorting.Crown
