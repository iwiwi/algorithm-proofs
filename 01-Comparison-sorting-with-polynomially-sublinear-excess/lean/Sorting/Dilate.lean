module

public import Sorting.Exhaust

@[expose] public section

/-!
# Homogeneity and return to physical coordinates
-/

namespace Sorting
noncomputable section
open Finset Match Stock

variable {L T b B θ : ℝ} {s t : Span} {I Q Ω : Type} {F : Ω → Q → Bool} {P : Ω → Prop}
  {X : I → Ω → ℝ}

def Span.dilate (s : Span) (h : 0 < L) : Span :=
  ⟨s.lo*L,s.hi*L,mul_lt_mul_of_pos_right s.lt h⟩

theorem Span.dilate_len (s : Span) (h : 0 < L) : (s.dilate h).len = s.len*L :=
  (sub_mul _ _ _).symm

theorem Span.dilate_rev (s : Span) (h : 0 < L) : (s.dilate h).rev = s.rev.dilate h := by
  simp [Span.dilate,Span.rev]

theorem Span.dilate_price (s : Span) (h : 0 < L) (B θ : ℝ) :
    (s.dilate h).price L B θ = lg L + s.fee B θ := by
  rw [price,dilate_len,lg_mul s.pos h,show L/(s.len*L) = 1/s.len by rw [mul_comm,← div_div,div_self h.ne'],fee,price]
  ring

theorem Match.Aligned.dilate (a : Aligned s t T b) (h : 0 < L) :
    Aligned (s.dilate h) (t.dilate h) (T*L) b := by
  have he : offset (s.dilate h) (t.dilate h) = offset s t*L := (sub_mul _ _ _).symm
  refine ⟨mul_pos a.tp h,a.bp,a.small,?_,mul_le_mul_of_nonneg_right a.high h.le,?_,?_,?_,?_⟩
  · rw [he];linarith only [mul_le_mul_of_nonneg_right a.gap h.le]
  · rw [Span.dilate_len];linarith only [mul_le_mul_of_nonneg_right a.wide h.le]
  · have hh := a.start
    unfold volume at hh ⊢
    rw [he,Span.dilate_len,Span.dilate_len]
    linarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg L)]
  · have hh := a.low
    unfold goodVol at hh ⊢
    rw [he,Span.dilate_len,Span.dilate_len]
    linarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg L)]
  · have hh := a.upper
    unfold goodVol at hh ⊢
    rw [he,Span.dilate_len,Span.dilate_len]
    linarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg L)]

theorem Match.Pairs.dilate [DecidableEq I] {z : I → Span} {u : Finset I} {m : ℕ}
    (a : Pairs z T b u m) (h : 0 < L) : Pairs (fun i => (z i).dilate h) (T*L) b u m := by
  induction a with
  | nil => exact .nil _
  | more hx hy hs ht _ ih =>
    exact .more hx hy (hs.dilate h) (by simpa only [Span.dilate_rev] using ht.dilate h) ih

theorem Oracle.divide (c : Oracle F P X) (h : 0 < L) :
    Oracle F P (fun i ω => X i ω/L) := by
  constructor
  · intro i t
    obtain ⟨q,r,hq⟩ := c.cut i (t*L)
    exact ⟨q,r,fun ω hω =>
      ⟨fun he => (le_div_iff₀ h).mpr ((hq ω hω).1 he),
        fun he => (div_le_iff₀ h).mpr ((hq ω hω).2 he)⟩⟩
  · intro i j he
    obtain ⟨q,hq⟩ := c.cmp i j he
    exact ⟨q,fun ω hω =>
      ⟨fun he => div_le_div_of_nonneg_right ((hq ω hω).1 he) h.le,
        fun he => div_le_div_of_nonneg_right ((hq ω hω).2 he) h.le⟩⟩

/-- All remaining numerical obligations, isolated from the comparison argument. -/
def Supplied (a : Params) (θ : ℝ) (cap : ℝ := 1) : Prop :=
  a.gain = Stock.gain ∧
  ∀ (N : ℕ) (B T : ℝ), 0 < B → B ≤ 1 → B ≤ cap → 1/2100 ≤ T → T ≤ 1/1000 →
    1/(a.rate * B)^a.p ≤ (N:ℝ) →
    ∃ c : Spec, Abundant c N ∧ c.h.b = a.rate*B ∧ c.h.T = T ∧ c.B = B ∧ c.θ = θ

theorem Supplied.produce {a : Params} {cap : ℝ} (ha : Supplied a θ cap) (hc : Admissible a θ) :
    FreeProduction a θ cap := by
  intro I inst dec L B hl hb hb' hh hm
  have hL := a.length_pos.trans_le hl
  have he := discount_bounds (hc.length.trans hl) (mul_pos a.rate_pos hb)
    ((mul_le_of_le_one_right a.rate_pos.le hb').trans hc.rate)
  have h₁ : 1/2100 ≤ discount L (a.rate*B)/L :=
    (le_div_iff₀ hL).mpr (by linarith only [he.1])
  have h₂ : discount L (a.rate*B)/L ≤ 1/1000 :=
    (div_le_iff₀ hL).mpr (by linarith only [he.2])
  obtain ⟨c,hN,hb₀,hT,hB,hθ⟩ := ha.2 _ _ _ hb hb' hh h₁ h₂ hm
  have hs := Stock.start hN ((Oracle.real (Interior L)).divide hL)
    (fun ω hω i => ⟨(div_pos (hω.2 i).1 hL).le,(div_le_one hL).mpr (hω.2 i).2.le⟩)
  apply hs.ret (fun z _ i => (z i).dilate hL)
  rintro ω _ z d ⟨hz,m,hh,hd⟩
  have hp := hh.dilate hL
  rw [Layout.target,hT,mul_right_comm _ _ L,div_mul_cancel₀ _ hL.ne',hb₀] at hp
  refine ⟨?_,m,c.h.level,hp,?_⟩
  · intro i
    obtain ⟨⟨hl',hh'⟩,h⟩ := hz i
    exact ⟨⟨mul_nonneg hl' hL.le,mul_le_of_le_one_left hL.le hh'⟩,
      (le_div_iff₀ hL).mp h.1,(div_le_iff₀ hL).mp h.2⟩
  · simp only [Span.dilate_price,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,ha.1]
    rw [hb₀,hB,hθ] at hd
    linarith only [hd]

end
end Sorting
