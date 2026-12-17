module

public import Sorting.Dilate

@[expose] public section

/-!
# Changing the allowance and power at a fixed product

The local cost requirements are preserved whenever the product B θ
decreases and the two separate bounds on θ are still satisfied.
-/

namespace Sorting
noncomputable section
open Tourney

variable {B θ b t ν q δ η g a : ℝ} {j R k m N : ℕ}

theorem Tourney.Budget.transfer {fresh : Bool} (h : Budget j B θ a δ η fresh)
    (hn : 0 ≤ b) (hp : 0 ≤ t) (hs : t ≤ 1/24) (hh : t*H ≤ 1)
    (he : t*b ≤ θ*B) : Budget j b t a δ η fresh := by
  refine ⟨hn,hp,hh,by linarith only [hs],h.jp,h.pay,h.cap,h.shift,h.lip,?_⟩
  linarith only [h.finance, mul_le_mul_of_nonneg_left he
    (show 0 ≤ 10*(H+3*K) by have := Hpos;have := Kpos;positivity)]

theorem Jitter.Rules.transfer (h : Rules R k m g a B θ ν q)
    (hn : 0 ≤ b) (hp : 0 ≤ t) (hs : t ≤ 1/24)
    (he : t*b ≤ θ*B) : Rules R k m g a b t ν q :=
  ⟨h.big,h.bp,h.bound,hn,hp,hs,h.bias,h.order,h.limit,by linarith only [he,h.tax],
    h.rp,h.kp,h.cover,h.scale,h.charge,h.tilt,h.error⟩

namespace Stock

theorem Abundant.transfer {c : Spec} (h : Abundant c N)
    (hn : 0 ≤ b) (hp : 0 ≤ t) (hs : t ≤ 1/24) (hh : t*H ≤ 1)
    (he : t*b ≤ c.θ*c.B) : Abundant {c with B := b, θ := t} N := by
  have r := h.rules
  refine ⟨⟨r.gp,r.gt,r.entry.transfer hn hp hs hh he,
    r.whole.transfer hn hp hs hh he,r.precise⟩,?_,h.speeds,h.top,h.floor,h.ceil⟩
  intro hd
  have s := h.staged hd
  exact ⟨s.staged,s.gp,s.mp,s.gm,s.gt,s.big,s.long,s.scales,s.rd,s.kd,s.gran,
    s.entry.transfer hn hp hs hh he,s.pivot.transfer hn hp hs hh he,
    s.whole.transfer hn hp hs hh he,fun dir => (s.star dir).transfer hn hp hs he,
    s.close,s.fine⟩

end Stock

/-- A rate increase can be exchanged for a restriction to small B. -/
theorem Supplied.transfer {c f : Params} (h : Supplied c θ)
    (hg : c.gain = f.gain) (hd : c.p = f.p)
    (hp : 0 ≤ t) (hs : t ≤ 1/24) (hh : t*H ≤ 1)
    (he : t*c.rate ≤ θ*f.rate) : Supplied f t c.rate := by
  refine ⟨hg.symm.trans h.1,?_⟩
  intro N B T hB hB' hc hT hT' hn
  let D := f.rate*B/c.rate
  have hcp := c.rate_pos
  have hfp := f.rate_pos
  have hD : 0 < D := by unfold D;positivity
  have hD' : D ≤ 1 := (div_le_one hcp).mpr
    ((mul_le_of_le_one_left hB.le f.rate_lt.le).trans hc)
  have hb : c.rate*D = f.rate*B := mul_div_cancel₀ _ hcp.ne'
  rw [← hd,← hb] at hn
  obtain ⟨u,hu,hu',hv,hw,hz⟩ := h.2 N D T hD hD' hD' hT hT' hn
  have ht : t*B ≤ u.θ*u.B := by
    rw [hw,hz]
    unfold D
    rw [← mul_div_assoc,le_div_iff₀ hcp]
    linarith only [mul_le_mul_of_nonneg_right he hB.le]
  exact ⟨_,hu.transfer hB.le hp hs hh ht,hu'.trans hb,hv,rfl,rfl⟩

end
end Sorting
