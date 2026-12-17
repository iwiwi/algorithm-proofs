module

public import Sorting.Rescale

@[expose] public section

/-!
# A temporary surcharge with faster growth

For q ≥ 1, producing intervals with allowance B/q and exponent qθ has
the same first-order cost as using B and θ. This makes it possible to
truncate short intervals much earlier. Bernoulli's inequality pays for
returning to B and θ before the actual pair comparisons.
-/

namespace Sorting
noncomputable section
open Finset Tourney Stock

variable {q : ℕ} {L B θ b y : ℝ} {a : Params}

theorem Span.accelerated (s : Span) (h : s.Within L) (hB : 0 ≤ B)
    (ht : 0 ≤ θ) (hq : 0 < q) :
    s.price L B θ ≤ s.price L (B/q) (θ*q) + (B-B/q) := by
  have hr : 1 ≤ L/s.len :=
    (one_le_div s.pos).mpr ((sub_le_self _ h.1).trans h.2)
  have hh := Real.one_le_rpow hr ht
  have hh' := one_add_mul_le_pow (a := (L/s.len)^θ-1) (by linarith only [hh]) q
  rw [add_sub_cancel] at hh'
  have hp : (0:ℝ) < q := Nat.cast_pos.mpr hq
  have he := mul_le_mul_of_nonneg_left hh' (div_nonneg hB hp.le)
  rw [price,price,Real.rpow_mul_natCast (zero_le_one.trans hr)]
  linarith only [he,div_mul_cancel₀ B hp.ne',
    congrArg (fun v => v*(L/s.len)^θ) (div_mul_cancel₀ B hp.ne')]

theorem Span.shorten (s : Span) (h : s.Within L) (hB : 0 ≤ B)
    (ht : 0 ≤ θ) (hq : 0 < q) (hy : y ≤ L)
    (hf : 2 ≤ θ*B*(L/y)^(θ*q)) :
    (s.pad L y).price L B θ ≤ s.price L (B/q) (θ*q) + (B-B/q) := by
  apply ((s.pad L y).accelerated (pad_spec h hy).1 hB ht hq).trans
  have hp : (0:ℝ) < q := Nat.cast_pos.mpr hq
  apply add_le_add_left (pad_price h hy (div_nonneg hB hp.le) _) _
  rw [show θ*q*(B/q) = θ*B by field_simp]
  exact hf

theorem Supplied.accelerate (ha : Supplied a θ) (hc : Admissible a θ)
    (hq : 0 < q) (hs : θ*q ≤ 1/24) (hu : θ*q*H ≤ 1)
    (hf : ∀ B, 0 < B → B ≤ 1 → 2 ≤ θ*B*(1/(a.rate*B)^a.p)^(θ*q)) :
    Production a θ := by
  intro I inst dec L B hl hb hb' hh hm
  let b := a.rate*B
  let y := L*b^a.p
  have hL := a.length_pos.trans_le hl
  have hbp : 0 < b := mul_pos a.rate_pos hb
  have hbs := (mul_le_of_le_one_right a.rate_pos.le hb').trans hc.rate
  have he := discount_bounds (hc.length.trans hl) hbp hbs
  have h₁ : 1/2100 ≤ discount L b/L :=
    (le_div_iff₀ hL).mpr (by linarith only [he.1])
  have h₂ : discount L b/L ≤ 1/1000 :=
    (div_le_iff₀ hL).mpr (by linarith only [he.2])
  have hy : y ≤ discount L b := by
    apply pair_floor (d := 0) hL hbp (by linarith) hc.hp (Nat.zero_le _)
      ((by positivity : 0 < L/2100).trans_le he.1)
    rw [div_le_iff₀ ((by positivity : 0 < L/2100).trans_le he.1),pow_zero]
    linarith only [he.1,hL]
  have hy' : y ≤ L := hy.trans (he.2.trans (by linarith))
  have hfloor : 2 ≤ θ*B*(L/y)^(θ*q) := by
    rw [show L/y = 1/(a.rate*B)^a.p by unfold y b;field_simp]
    exact hf B hb hb'
  obtain ⟨c,hN,hb₀,hT,hB,hθ⟩ := ha.2 _ _ _ hb hb' hh h₁ h₂ hm
  have hp : (0:ℝ) < q := Nat.cast_pos.mpr hq
  have hq' : θ*q*(B/q) ≤ c.θ*c.B := by rw [hB,hθ];apply le_of_eq;field_simp
  have hA := hN.transfer (div_nonneg hb.le hp.le) (mul_nonneg hc.hθ.le hp.le) hs hu hq'
  have hx := Stock.start hA ((Oracle.real (Interior L)).divide hL)
    (fun ω hω i => ⟨(div_pos (hω.2 i).1 hL).le,(div_le_one hL).mpr (hω.2 i).2.le⟩)
  apply hx.ret (fun z _ i => ((z i).dilate hL).pad L y)
  rintro ω _ z d ⟨hz,m,hh',hd⟩
  have hmatch := hh'.dilate hL
  change Match.Pairs _ (c.h.target*L) c.h.b _ _ at hmatch
  rw [Layout.target,hT,mul_right_comm _ _ L,div_mul_cancel₀ _ hL.ne',hb₀] at hmatch
  have hw (i) : ((z i).dilate hL).Within L ∧ ((z i).dilate hL).Has (ω i) := by
    obtain ⟨⟨hl',hh''⟩,h⟩ := hz i
    exact ⟨⟨mul_nonneg hl' hL.le,mul_le_of_le_one_left hL.le hh''⟩,
      (le_div_iff₀ hL).mp h.1,(div_le_iff₀ hL).mp h.2⟩
  have hm' : y ≤ discount L b * 2^c.h.level :=
    hy.trans (le_mul_of_one_le_right ((by positivity : 0 ≤ L/2100).trans he.1)
      (one_le_pow₀ (by norm_num)))
  refine ⟨?_,m,c.h.level,hmatch.pad hm',?_⟩
  · intro i
    obtain ⟨h₃,h₄,h₅⟩ := Span.pad_spec (hw i).1 hy'
    exact ⟨⟨h₃.1,h₃.2,(le_max_left _ _).trans_eq h₅.symm⟩,(hw i).2.mono h₄⟩
  · have hv := sum_le_sum (s := univ)
      (fun i _ => Span.shorten _ (hw i).1 hb.le hc.hθ.le hq hy' hfloor)
    simp only [Span.dilate_price,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul] at hv
    change (d:ℝ) + (∑ i, (z i).fee (B/q) (θ*q)) - m*(c.h.b/4) ≤
      (Fintype.card I:ℝ)*(B/q-gain*c.h.b) at hd
    rw [hb₀] at hd
    rw [ha.1]
    linarith only [hd,hv]

end
end Sorting
