module

public import Sorting.Coupon

@[expose] public section

/-!
# Tournament operations on initial intervals and on their reversals
-/

namespace Sorting
noncomputable section
open Finset
open scoped Classical

def Span.mirror (s : Span) (L : ℝ) : Span := ⟨L-s.hi,L-s.lo,sub_lt_sub_left s.lt _⟩

@[simp] theorem Span.mirror_len (s : Span) (L : ℝ) : (s.mirror L).len = s.len := by
  simp only [Span.mirror,Span.len];ring
@[simp] theorem Span.mirror_fee (s : Span) (L B θ : ℝ) :
    (s.mirror L).fee B θ = s.fee B θ := by simp only [Span.fee,Span.price,Span.mirror_len]

theorem Span.mirror_has {s : Span} {x L : ℝ} (h : s.Has (L-x)) : (s.mirror L).Has x :=
  ⟨by dsimp [mirror];linarith only [h.2],by dsimp [mirror];linarith only [h.1]⟩

variable {fresh : Bool} {Ω I Q α : Type} {F : Ω → Q → Bool} {P : Ω → Prop} {X : I → Ω → ℝ}
  {u : Finset I} {L B θ a δ η : ℝ} {y z : I → Span}

theorem Oracle.back (c : Oracle F P X) (L : ℝ) :
    Oracle F P (fun i ω => L-X i ω) := by
  constructor
  · intro i t
    obtain ⟨q,b,h⟩ := (c.cut i).neg (t-L)
    refine ⟨q,b,?_⟩
    intro ω hω
    dsimp only at h ⊢
    exact ⟨fun he => by linarith! only [(h ω hω).1 he],
      fun he => by linarith! only [(h ω hω).2 he]⟩
  · intro i j hi
    obtain ⟨q,h⟩ := c.cmp j i hi.symm
    exact ⟨q,fun ω hω => ⟨fun he => sub_le_sub_left ((h ω hω).1 he) _,
      fun he => sub_le_sub_left ((h ω hω).2 he) _⟩⟩

namespace Tourney
variable {s : Finset α} {f : α → ℝ} {J : ℕ}

theorem harvest (h : Garden s f δ fresh) (hb : Budget J B θ a δ η fresh) [DecidableEq I]
    (c : Oracle F P X) (hm : u.card = size J)
    (hl : 1/10 ≤ L) (hu : L ≤ 1)
    (hw : ∀ i ∈ u, 1/10 ≤ (y i).len ∧ (y i).len ≤ L ∧ L-(y i).len ≤ η)
    (hx : ∀ ω, P ω → ∀ i ∈ u, 0 ≤ X i ω ∧ X i ω ≤ L) :
    Game F P (fun ω (z : I → Span) d =>
      (∀ i ∈ u, (z i).Within L ∧ (z i).Has (X i ω)) ∧
      ∃ t ⊆ u, (∀ i ∈ t, Hit s f δ L (z i)) ∧
        (d:ℝ)+delta u y z B θ ≤ a*t.card - (a*credit fresh/2)*u.card) := by
  have hp : 0 < L := by linarith only [hl]
  have hs : Small L θ a (adjust L B θ) := ⟨hp,hb.tp,hb.tiny,hb.pay,(hb.adj hl hu).1⟩
  have hg := targeted c hm hx hs hb.jp hb.cap (h.support hb hp) h.test hb.lip h.plentiful
  apply Game.mono hg (fun _ h => h)
  intro ω _ z d ho
  let t := u.filter fun i => Hit s f δ L (z i)
  have he : ∑ i ∈ u, coupon s f δ L a (z i) = a*t.card := by
    simp only [coupon,t,← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
  have hv : (u.card:ℝ)*(lg L + adjust L B θ - 20*η) ≤ ∑ i ∈ u, (y i).fee B θ :=
    size_le_sum fun i hi => hb.enlarge (hw i hi).1 (hw i hi).2.1 (hw i hi).2.2
  have h₁ := ho.2.trans (hb.gross_bound hl hu)
  simp only [net,adjust_eq _ hp B θ,sum_sub_distrib,he] at h₁
  refine ⟨ho.1,t,filter_subset _ _,fun i hi => (mem_filter.mp hi).2,?_⟩
  rw [delta,sum_sub_distrib]
  rw [hm] at hv ⊢
  linarith only [hv,h₁]

theorem reverse_harvest (h : Garden s f δ fresh) (hb : Budget J B θ a δ η fresh) [DecidableEq I]
    (c : Oracle F P X) (hm : u.card = size J)
    (hl : 1/10 ≤ L) (hu : L ≤ 1)
    (hw : ∀ i ∈ u, 1/10 ≤ (y i).len ∧ (y i).len ≤ L ∧ L-(y i).len ≤ η)
    (hx : ∀ ω, P ω → ∀ i ∈ u, 0 ≤ X i ω ∧ X i ω ≤ L) :
    Game F P (fun ω (z : I → Span) d =>
      (∀ i ∈ u, (z i).Within 1 ∧ (z i).Has (X i ω)) ∧
      ∃ t ⊆ u, (∀ i ∈ t, (z i).hi = L ∧
        ∃ j ∈ s, |2*(L-(z i).lo)-L*f j| ≤ 4*δ*L) ∧
        (d:ℝ)+delta u y z B θ ≤ a*t.card - (a*credit fresh/2)*u.card) := by
  apply (harvest h hb (c.back L) hm hl hu hw (fun ω hω i hi =>
    ⟨sub_nonneg.mpr (hx _ hω _ hi).2,sub_le_self _ (hx _ hω _ hi).1⟩)).ret
      (fun z _ i => (z i).mirror L)
  intro ω _ z d ho
  obtain ⟨h₁,t,ht,h₂,h₃⟩ := ho
  refine ⟨?_,t,ht,?_,?_⟩
  · intro i hi
    obtain ⟨⟨hx',hy'⟩,h₄⟩ := h₁ i hi
    exact ⟨⟨sub_nonneg.mpr hy',(sub_le_self _ hx').trans hu⟩,Span.mirror_has h₄⟩
  · intro i hi
    obtain ⟨h₄,j,hj,h₅⟩ := h₂ i hi
    exact ⟨by simp [Span.mirror,h₄],j,hj,by simpa only [Span.mirror,sub_sub_cancel] using h₅⟩
  · simpa only [delta,Span.mirror_fee] using h₃

end Tourney
end
end Sorting
