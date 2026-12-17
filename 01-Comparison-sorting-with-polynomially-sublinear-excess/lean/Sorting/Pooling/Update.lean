module

public import Sorting.Pooling.Direction

@[expose] public section

/-!
# Retaining the unchanged endpoint and certifying the renewed endpoint
-/

namespace Sorting.Pooling.Gear
open Finset

noncomputable section


open Fold
open Jitter (node clip Fine)
variable {B h Z P S ν : ℝ} {j k : ℕ} {D : ℕ → ℝ} {d : ℕ} {p : Label h j}
  {s : Setup Z h} {y z t : Span} {r : Rig B h} {e : ℝ}

theorem precise (hz : (r.R:ℝ)*z.len ≤ 4871/10000)
    (hf : Fine z r.K r.A P S D k t d) : Precise B (node z r.K k) z t := by
  have he : (6*r.A+1/r.K)*z.len ≤ B/10^26 := by
    have hp := r.ap
    apply (mul_le_mul_of_nonneg_left (r.short_slot hz).1
      (by positivity : 0 ≤ 6*r.A+1/r.K)).trans
    rw [mul_one_div,div_le_iff₀ r.R_pos]
    exact r.move
  exact ⟨hf.inside,by linarith only [hf.low,he],by linarith only [hf.high,he]⟩

theorem ready_fine (hz : z.Within 1) (hl : 4809/10000 ≤ (r.R:ℝ)*z.len)
    (hf : Fine z r.K r.A P S D k t d) : Ready B t ∧ t.fee B theta ≤ lg t.len+B*r.G := by
  refine r.ready ⟨hz.1.trans hf.inside.1,hf.inside.2.trans hz.2⟩ ?_
  linarith only [hl,mul_le_mul_of_nonneg_left hf.width r.R_pos.le]

theorem ready_coarse (r : Rig B h) (hz : z.Within 1) (hl : 4809/10000 ≤ (r.R:ℝ)*z.len) :
    Ready B z ∧ z.fee B theta ≤ lg z.len+B*r.G := by
  apply r.ready hz
  linarith only [mul_le_mul_of_nonneg_left hl r.K_pos.le,r.K_one]

theorem renewed (hz : (r.R:ℝ)*z.len ≤ 4871/10000)
    (hf : Fine z r.K r.A P S D k t d) {c : ℝ} (he : near z r.K c k e) :
    |t.lo-(c+e)| ≤ r.ρ ∧ |t.hi-(c+e)| ≤ r.ρ := by
  have ht : z.len/(2*r.K) ≤ B/10^26 := by
    have hp := r.K_pos
    have hu := hp.ne'
    have hn := (r.short_slot hz).1
    have hb : 1/(r.K:ℝ) ≤ B/10^26*r.R := by linarith only [r.move,r.ap]
    rw [div_le_iff₀ hp] at hb
    rw [div_le_iff₀ (by positivity)]
    apply hn.trans
    rw [div_le_iff₀ r.R_pos]
    linarith only [hb]
  have ha := precise hz hf
  have he' := abs_le.mp (he.trans ht)
  rw [abs_le,abs_le]
  constructor <;> constructor <;>
    linarith only [he'.1,he'.2,ha.lower,ha.upper,t.lt,r.rt]

theorem keep (hj : j+1 ≤ 6) (hv : On Z j p.2) (hy : Fits r.γ r.ρ p y)
    (ha : Across B ν z y) (ht : t.Inside z)
    (he : e ∈ r.n.points)
    (hm : |t.lo-(center p+e)| ≤ r.ρ ∧ |t.hi-(center p+e)| ≤ r.ρ) (b : Bool) :
    Fits r.γ r.ρ (s.next j p (b,e)) (clip y t b) := by
  obtain ⟨h₁,h₂⟩ := s.fresh_point hj r.n hv b he
  unfold Fits Fold.low high
  rw [h₁,h₂]
  change _ ∧ _ at hy
  cases b
  · have hd := high_edges p.2.2.1.x p.2.2.2.x e j
    rw [hd.1,hd.2]
    simp only [Setup.next,renew,inherit_limit _ _ _ (by decide : true ≠ false),
      clip,dite_eq_left (ha.sides ht),Bool.false_eq_true,ite_false]
    exact ⟨hm.1,hy.2⟩
  · have hd := low_edges p.2.2.1.x p.2.2.2.x e j
    rw [hd.1,hd.2]
    simp only [Setup.next,renew,inherit_limit _ _ _ (by decide : false ≠ true),
      clip,dite_eq_left (ha.sides ht),ite_true]
    exact ⟨hy.1,hm.2⟩

end
end Sorting.Pooling.Gear
