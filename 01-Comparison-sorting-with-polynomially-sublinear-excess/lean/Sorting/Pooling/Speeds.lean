module

public import Sorting.Pooling.Slopes

@[expose] public section

/-!
# A common speed usable for actual pivot lengths near 0.485
-/

namespace Sorting.High
open Lines
open Finset

noncomputable section


open scoped Classical
structure Pivot (H i : ℕ) (g U : ℝ) : Prop where
  lo : 481/1000 ≤ U
  hi : U ≤ 487/1000
  close : |(i:ℝ)/H*U-1| ≤ 1/g^10

variable {α : Type} {H J i k R : ℕ} {g d w q b U : ℝ} {s : Finset α} {f z' : α → ℝ}
  {z : ℕ → ℝ}

theorem Pivot.bounds (h : Scale H J g) (hp : Pivot H i g U) (hb : 0 < b)
    (hs : b*g^12 ≤ 1) :
    48/100 ≤ short g b U ∧ wide g b U ≤ 1/2 ∧ short g b U ≤ wide g b U := by
  have hg := h.pos
  have hl := scale_bound h.big hb hs (show 2 ≤ 11 by decide)
  have hu := scale_bound h.big hb hs (show 10 ≤ 11 by decide)
  have hU : 0 < U := by linarith only [hp.lo]
  have h₁ := mul_le_mul_of_nonneg_left hl hU.le
  have h₂ := mul_le_mul_of_nonneg_left hu hU.le
  unfold short wide
  constructor
  · linarith only [h₁,hp.lo]
  · exact ⟨by linarith only [h₂,hp.hi],mul_le_mul_of_nonneg_left
      (by linarith only [show 0 < b*g^2 by positivity, show 0 < b*g^10 by positivity]) hU.le⟩

theorem Pivot.fits (h : Scale H J g) (hp : Pivot H i g U) (hi : i ∈ speeds H)
    (hb : 0 < b) (hs : b*g^12 ≤ 1) : Fits g ((i:ℝ)/H) (short g b U) := by
  obtain ⟨hl,hu⟩ := h.speed hi
  have hg := h.pos
  have hh : 0 < (i:ℝ)/H := by linarith only [hl]
  have hU : 0 < U := by linarith only [hp.lo]
  refine ⟨hl,hu,?_⟩
  rw [short,show (i:ℝ)/H*(U*(1-b*g^2))-1 = ((i:ℝ)/H*U-1) - (i:ℝ)/H*U*(b*g^2) by ring]
  apply (abs_sub _ _).trans
  rw [abs_of_pos (by positivity : 0 < (i:ℝ)/H*U*(b*g^2))]
  have hB : b*g^2 ≤ 1/g^10 := by
    rw [le_div_iff₀ (by positivity),mul_assoc,← pow_add]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h.one (by decide)) hb.le).trans hs
  have hv : (i:ℝ)/H*U ≤ 2 := by linarith only [mul_le_mul hu hp.hi hU.le (by norm_num)]
  apply (add_le_add hp.close (mul_le_mul hv hB (by positivity) (by norm_num))).trans
  rw [← mul_div_assoc,← add_div,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left (h.large (show 0 < 2 by decide)) (pow_pos hg 8).le,
    pow_pos hg 8]

theorem block_long (h : Scale H J g) (hd : Dense R g s f)
    (hw : Walk g d w s f z) (hd₀ : 48/100 ≤ d) (hi : Fits g ((i:ℝ)/H) d)
    (hk : k ∈ rich g s f) (ha : Works H J (part g s f k) f i) :
    ∃ l ∈ longs s f g w z R, k*g^6 - 2 ≤ z l ∧ z l ≤ ((k:ℝ)+1)*g^6+2 := by
  have hg := h.pos
  have hg₁ := h.large (show 0 < 6 by decide)
  have hx : ∃ x, x ∈ part g s f k := by
    have hh := (rich_cloud h hd hk).nonempty
    exact card_pos.mp (Nat.cast_pos.mp hh)
  obtain ⟨x,hx⟩ := hx
  obtain ⟨hx',_,hx₁⟩ := hd.bound hg hx
  have hh : 0 ≤ k*g^6 - 2 := by linarith only [hx₁,(hd.loc x hx').1,hd.long,hg₁]
  obtain ⟨m,hm,hm'⟩ := hw.first hh
  obtain ⟨u,hu,j,hj⟩ := h.phase ha (z m+w/2)
  obtain ⟨hs,hl,hv⟩ := hd.bound hg hu
  have hl' : 1/2 ≤ f u - (z m + w/2) := by linarith only [hl,hm',hw.hi]
  have hu' : f u - (z m+w/2) ≤ g^6+2 := by linarith only [hv,hm,hw.lo,hw.inc]
  obtain ⟨hp,he⟩ := hi.locate h.big hl' hu' hj
  have he' : |f u - (z m + (j.toNat:ℝ)*d + w/2)| ≤ 8/g := by
    rw [← Int.cast_natCast,Int.toNat_of_nonneg hp,add_right_comm]
    exact he
  obtain ⟨l,h₁,h₂,h₃⟩ := hw.intercept m j.toNat ⟨u,hs,he'⟩
  have ht : 8/g ≤ 1 := (div_le_one hg).mpr (by linarith only [h.big])
  have he'' : z l ≤ f u + 1 := by
    linarith only [(abs_le.mp he').1,ht,h₃,hw.lo,hw.inc]
  have hloc : (l:ℝ)*(48/100) ≤ z l := by
    rw [hw.distance]
    exact (mul_le_mul_of_nonneg_left hd₀ (Nat.cast_nonneg _)).trans
      (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hw.inc)))
  have hlt : l < R := Nat.cast_lt (α := ℝ) |>.mp (by
    linarith only [he'',(hd.loc u hs).2,hloc,hg₁,hd.long])
  exact ⟨l,mem_filter.mpr ⟨mem_range.mpr hlt,h₁⟩,hm.trans h₂,
    by linarith only [he'',hv]⟩

theorem long_count (h : Scale H J g) (hd : Dense R g s f)
    (hw : Walk g d w s f z) (hd₀ : 48/100 ≤ d) (hi : Fits g ((i:ℝ)/H) d)
    {t : Finset ℕ} (ht : 20*(R:ℝ) ≤ g^7*t.card)
    (hv : ∀ k ∈ t, k ∈ rich g s f ∧ Works H J (part g s f k) f i) :
    (R:ℝ) ≤ g^8*(longs s f g w z R).card := by
  let B (l : ℕ) := t.filter fun k : ℕ => k*g^6-2 ≤ z l ∧ z l ≤ ((k:ℝ)+1)*g^6+2
  have hg := h.large (show 0 < 6 by decide)
  have hp := pow_pos h.pos 6
  have he (l : ℕ) : ((B l).card:ℝ) ≤ 4 := by
    have hh (k) (hk : k ∈ B l) :
        (z l - g^6-2)/g^6 ≤ (k:ℝ) ∧ (k:ℝ) ≤ (z l+2)/g^6 := by
      obtain ⟨_,h₁,h₂⟩ := mem_filter.mp hk
      rw [div_le_iff₀ hp,le_div_iff₀ hp]
      constructor <;> linarith only [h₁,h₂]
    have hlo : z l - g^6 - 2 ≤ z l + 2 := by linarith only [hg]
    apply (count_naturals (div_le_div_of_nonneg_right hlo hp.le) hh).trans
    rw [← sub_div,← le_sub_iff_add_le,div_le_iff₀ hp]
    linarith only [hg]
  have hh : (t.card:ℝ) ≤ ((longs s f g w z R).card:ℝ)*4 := by
    apply card_cover (w := B) _ (fun l _ => he l)
    intro k hk
    obtain ⟨l,hl,ha⟩ := block_long h hd hw hd₀ hi (hv k hk).1 (hv k hk).2
    exact ⟨l,hl,mem_filter.mpr ⟨hk,ha⟩⟩
  have h₁ := mul_le_mul_of_nonneg_left hh (pow_pos h.pos 7).le
  have h₂ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h.one (show 7 ≤ 8 by decide))
    (Nat.cast_nonneg (α := ℝ) (longs s f g w z R).card)
  linarith only [h₁,h₂,ht,Nat.cast_nonneg (α := ℝ) R]

theorem cover_length (h : Scale H J g) (hp : Pivot H i g U) (hb : 0 < b)
    (hw : Walk g (short g b U) (wide g b U) s f z)
    (he : (R:ℝ) ≤ g^8*(longs s f g (wide g b U) z R).card) :
    (R:ℝ)*U ≤ z R := by
  have hg := h.pos
  have hU : 0 < U := by linarith only [hp.lo]
  have hn := Nat.cast_nonneg (α := ℝ) (longs s f g (wide g b U) z R).card
  have hh := mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ U*b*g^2)
  rw [hw.distance]
  unfold short wide at *
  linarith only [hh,mul_nonneg hn (show 0 ≤ U*b*g^2 by positivity)]

theorem slots (h : Scale H J g) (hd : Dense R g s f)
    (hb : 0 < b) (hs : b*g^12 ≤ 1) {v : Finset ℕ} (hv : v ⊆ speeds H)
    (hm : H ≤ 100*v.card) :
    ∃ i ∈ v, ∀ U, Pivot H i g U →
      ∃ z : ℕ → ℝ, Walk g (short g b U) (wide g b U) s f z ∧ (R:ℝ)*U ≤ z R := by
  obtain ⟨i,hi,t,ht,ha⟩ := active_speed h hd hv hm
  refine ⟨i,hi,?_⟩
  intro U hp
  obtain ⟨h₁,h₂,h₃⟩ := hp.bounds h hb hs
  have hw := cursor_walk (by linarith only [h₁] : 1/3 ≤ short g b U) h₂ h₃ g s f
  exact ⟨_,hw,cover_length h hp hb hw (long_count h hd hw h₁ (hp.fits h (hv hi) hb hs) ht ha)⟩


end
end Sorting.High
