module

public import Sorting.Walk

@[expose] public section

/-!
# Transferring the all-phase estimate to the actual slot width
-/

namespace Sorting.Lines
noncomputable section
open Finset
open scoped Classical

variable {α : Type} {H J i k R : ℕ} {g d w q x y a : ℝ} {s : Finset α} {f : α → ℝ}
  {z : ℕ → ℝ}

structure Fits (g q d : ℝ) : Prop where
  lo : 2 ≤ q
  hi : q ≤ 3
  err : |q*d-1| ≤ 1/g^8

theorem Scale.speed (h : Scale H J g) (hi : i ∈ speeds H) :
    2 ≤ (i:ℝ)/H ∧ (i:ℝ)/H ≤ 3 := by
  have he := speeds_mem hi
  exact ⟨(le_div_iff₀ (Nat.cast_pos.mpr h.hp)).mpr he.1,
    (div_le_iff₀ (Nat.cast_pos.mpr h.hp)).mpr he.2.le⟩

theorem Scale.phase (h : Scale H J g) (hw : Works H J s f i) (a : ℝ) :
    ∃ x ∈ s, ∃ j : ℤ, |((i:ℝ)/H)*(f x-a) - j| ≤ 2/g := by
  obtain ⟨x,hx,j,hj⟩ := hw (i*a)
  have hp : 0 < (H:ℝ) := Nat.cast_pos.mpr h.hp
  have hg := h.pos
  refine ⟨x,hx,j,?_⟩
  rw [div_mul_eq_mul_div,div_sub' hp.ne',abs_div,abs_of_pos hp,div_le_iff₀ hp]
  rw [show (i:ℝ)*(f x-a) - (H:ℝ)*j = i*f x-(i*a+H*(j:ℝ)) by ring]
  apply hj.trans
  rw [h.h,h.j,div_mul_eq_mul_div,le_div_iff₀ hg]
  exact le_of_eq (by ring)

theorem Fits.locate {j : ℤ} (h : Fits g q d) (hg : 100000 ≤ g)
    (hp : 1/2 ≤ x-a) (hu : x-a ≤ g^6+2) (he : |q*(x-a) - j| ≤ 2/g) :
    0 ≤ j ∧ |x-(a+j*d)| ≤ 8/g := by
  have hg' : 0 < g := by linarith only [hg]
  have hg₁ : 1 ≤ g := by linarith only [hg]
  have ht : 2/g ≤ 1 := (div_le_one hg').mpr (by linarith only [hg])
  obtain ⟨h₁,h₂⟩ := abs_le.mp he
  have hq : 0 < q := by linarith only [h.lo]
  have h₀ : (0:ℝ) ≤ j := by
    have hh := mul_le_mul h.lo hp (by norm_num) hq.le
    linarith only [hh,h₂,ht]
  have hj : (j:ℝ) ≤ 10*g^6 := by
    have hh := mul_le_mul h.hi hu (by linarith only [hp]) (by norm_num)
    linarith only [hh,h₁,ht,one_le_pow₀ (n := 6) hg₁]
  have hb : |(j:ℝ)*(q*d-1)| ≤ 1/g := by
    rw [abs_mul,abs_of_nonneg h₀]
    apply le_trans (mul_le_mul hj h.err (abs_nonneg _) (by positivity))
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) hg']
    linarith only [mul_le_mul_of_nonneg_left hg (pow_pos hg' 7).le,pow_pos hg' 7]
  refine ⟨Int.cast_nonneg_iff.mp h₀,?_⟩
  apply (mul_le_mul_iff_of_pos_left hq).mp
  rw [← abs_of_pos hq,← abs_mul,abs_of_pos hq,
    show q*(x-(a+(j:ℝ)*d)) = (q*(x-a)-j) - j*(q*d-1) by ring]
  apply (abs_sub _ _).trans ((add_le_add he hb).trans _)
  rw [← add_div,← mul_div_assoc,div_le_div_iff_of_pos_right hg']
  linarith only [h.lo]

theorem block_long (h : Scale H J g) (hd : Dense R g s f)
    (hw : Walk g d w s f z) (hi : Fits g ((i:ℝ)/H) d)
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
  have hlt : l < R := Nat.cast_lt (α := ℝ) |>.mp (by
    linarith only [he'',(hd.loc u hs).2,(hw.loc l).1,hg₁,hd.long])
  exact ⟨l,mem_filter.mpr ⟨mem_range.mpr hlt,h₁⟩,hm.trans h₂,
    by linarith only [he'',hv]⟩

end
end Sorting.Lines
