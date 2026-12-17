module

public import Sorting.Pooling.Clusters

@[expose] public section

/-!
# Matching the reverse tournament to a bucket of actual upper endpoints
-/

namespace Sorting.Pooling
open Finset

noncomputable section


open scoped Classical
open Tourney (size)
open Crown (Request error)
open Fold (distribute)

variable {I A D Ω Q : Type} [DecidableEq I] [Fintype D]
  {u : Finset I} {B L a δ κ N : ℝ} {r : Request A N} {J : ℕ}
  {f : Ω → Q → Bool} {g : I → Ω → ℝ} {P : Ω → Prop} {z : I → Span}

theorem reflect_grant (h : Crown.Fits r B L a δ J) (c : Oracle f P g)
    (hc : u.card = size J)
    (hu : ∀ i ∈ u, (z i).lo = 0 ∧ 1/200 ≤ (z i).hi ∧ (z i).hi ≤ L ∧ L-(z i).hi ≤ 2*κ)
    (hp : ∀ ω, P ω → Proper B g ω z)
    (t : A → D) (d₀ : D) {w : D → ℝ} (hw : ∀ i, In01 (w i)) :
    Game f P (fun ω (y : Delivery I D) d =>
      (∀ i ∈ u, Good B g ω y.z i) ∧ y.sent ⊆ u ∧
      (∀ i ∈ y.sent, ∃ j ∈ r.s, (y.z i).hi = L ∧ |(y.z i).len-r.lo j| ≤ 2*δ ∧ y.f i = t j) ∧
      (d:ℝ)+bill B z y.z u ≤
        (error B a+800*κ)*u.card + a*((∑ i ∈ y.sent, w (y.f i))-u.card*value w (distribute r t))) := by
  have hh (ω) (hω : P ω) (i) (hi : i ∈ u) : 0 ≤ L-g i ω ∧ L-g i ω ≤ L := by
    have he := (hp ω hω i).2
    exact ⟨sub_nonneg.mpr (he.2.trans (hu i hi).2.2.1),
      sub_le_self _ ((hu i hi).1.symm.le.trans he.1)⟩
  have h₁ (i) (hi : i ∈ u) : Crown.fee B L-(z i).fee B theta ≤ 800*κ := by
    obtain ⟨he,hl,hr,hk⟩ := hu i hi
    have hi : (z i).len = (z i).hi := by rw [Span.len,he,sub_zero]
    apply enlarge h.hs.bp.le <;> rwa [hi]
  apply (grant h (c.back L) hc hh t d₀ hw).ret
    (fun y _ => ⟨fun i => (y.z i).mirror L,y.sent,y.f⟩)
  intro ω _ y d ho
  obtain ⟨h₂,h₃,h₄,h₅⟩ := ho
  refine ⟨?_,h₃,?_,?_⟩
  · intro i hi
    obtain ⟨⟨hl,hr⟩,hs,hx⟩ := h₂ i hi
    refine ⟨⟨sub_nonneg.mpr hr,(sub_le_self _ hl).trans h.hs.hi,?_⟩,Span.mirror_has hx⟩
    rw [Span.mirror_len]
    exact hs.2.2
  · intro i hi
    obtain ⟨j,hj,he,hv,hf⟩ := h₄ i hi
    exact ⟨j,hj,by simp only [Span.mirror,he,sub_zero],
      by rwa [Span.mirror_len,Span.len,he,sub_zero],hf⟩
  · have he := sum_le_size h₁
    simp only [bill,Span.mirror_fee,sum_sub_distrib] at h₅ he ⊢
    linarith only [h₅,he]

end
end Sorting.Pooling
