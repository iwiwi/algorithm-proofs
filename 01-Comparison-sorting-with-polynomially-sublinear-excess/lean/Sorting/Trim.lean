module

public import Sorting.Production

@[expose] public section

/-!
# Very narrow intervals can be padded for free

At sufficiently small widths the price decreases as the width increases.
This lets the continuous construction use arbitrarily narrow intervals.
The polynomial floor in the reduction is restored in a single final step.
-/

namespace Sorting
open Finset
noncomputable section


theorem padding_price {x y L B θ : ℝ} (hx : 0 < x) (h : x ≤ y) (hL : 0 < L)
    (hB : 0 ≤ B) (hy : 2 ≤ θ*B*(L/y)^θ) :
    lg y + B*(L/y)^θ ≤ lg x + B*(L/x)^θ := by
  have yp := hx.trans_le h
  have hr := div_pos yp hx
  have hpos := Real.rpow_pos_of_pos (div_pos hL yp) θ
  have hln := Real.log_nonneg (show 1 ≤ y/x by rw [le_div_iff₀ hx,one_mul]; exact h)
  have hl : lg (y/x) ≤ 2*Real.log (y/x) := by
    rw [lg,Real.logb,div_le_iff₀ (Real.log_pos (by norm_num))]
    linarith only [mul_le_mul_of_nonneg_left ln2_half hln]
  have hg := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hr θ)
  rw [Real.log_rpow hr] at hg
  have he : (L/x)^θ = (L/y)^θ * (y/x)^θ := by
    rw [← Real.mul_rpow (div_pos hL yp).le hr.le]
    congr 1
    field_simp
  rw [he]
  rw [lg_div yp hx] at hl
  linarith only [hl,mul_le_mul_of_nonneg_right hy hln,
    mul_le_mul_of_nonneg_left hg (mul_nonneg hB hpos.le)]

/-- For any fixed positive exponent a sufficiently large polynomial
degree puts the cutoff into the decreasing part of the price. -/
def FloorSafe (c : Params) (θ : ℝ) (cap : ℝ := 1) := ∀ B : ℝ, 0 < B → B ≤ 1 → B ≤ cap →
    2 ≤ θ * B * (1/(c.rate * B)^c.p)^θ

theorem floorSafe_of {c : Params} {θ : ℝ} (ht : 0 < θ)
    (hp : 4 ≤ (c.p:ℝ)*θ) (hr : 2*c.rate^4 ≤ θ) : FloorSafe c θ := by
  intro B hb hB _
  have hrp := c.rate_pos
  have hbi : 1 ≤ 1/(c.rate*B) := by
    rw [one_le_div (by positivity)]
    exact (mul_le_of_le_one_right hrp.le hB).trans c.rate_lt.le
  rw [← one_div_pow,← Real.rpow_natCast_mul (by positivity)]
  apply le_trans _ (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hbi hp)
    (by positivity : 0 ≤ θ*B))
  rw [show (4:ℝ) = (↑(4:ℕ):ℝ) by norm_num,Real.rpow_natCast,one_div_pow,
    ← mul_div_assoc, mul_one,le_div_iff₀ (by positivity),mul_pow]
  have h4 : B^4 ≤ B := pow_le_of_le_one hb.le hB (by decide)
  linarith only [mul_le_mul_of_nonneg_right hr hb.le,
    mul_le_mul_of_nonneg_left h4 (pow_nonneg hrp.le 4)]

namespace Span
variable {s : Span} {L B θ b y : ℝ} {p : ℕ}

def Within (s : Span) (L : ℝ) := 0 ≤ s.lo ∧ s.hi ≤ L

def pad (s : Span) (L y : ℝ) : Span :=
  let t := min s.lo (L-y)
  if h : s.len < y then
    ⟨t,t+y,lt_add_of_pos_right _ (s.pos.trans h)⟩
  else s

theorem pad_eq (h : y ≤ s.len) : s.pad L y = s := by
  simp only [pad,dite_eq_right (not_lt.mpr h)]

theorem pad_spec (h : s.Within L) (hy : y ≤ L) :
    (s.pad L y).Within L ∧ s.Inside (s.pad L y) ∧
    (s.pad L y).len = max y s.len := by
  rcases lt_or_ge s.len y with hl|hl
  · simp only [pad,dite_eq_left hl,max_eq_left hl.le,Within,Inside]
    dsimp only [len]
    have hw := h.2
    have he : s.hi - s.lo < y := hl
    refine ⟨⟨le_min h.1 (sub_nonneg.mpr hy),?_⟩,⟨min_le_left _ _,?_⟩,?_⟩
    · linarith only [min_le_right s.lo (L-y)]
    · rw [← sub_le_iff_le_add]
      exact le_min (by linarith) (by linarith)
    · ring
  · rw [pad_eq hl,max_eq_right hl]
    exact ⟨h,s.refl,rfl⟩

theorem pad_price (h : s.Within L) (hy : y ≤ L) (hB : 0 ≤ B)
    (hp : 2 ≤ θ*B*(L/y)^θ) : (s.pad L y).price L B θ ≤ s.price L B θ := by
  rw [price,(pad_spec h hy).2.2]
  rcases le_total y s.len with hl|hl
  · rw [max_eq_right hl]; exact le_rfl
  · rw [max_eq_left hl]
    exact padding_price s.pos hl ((s.pos.trans_le hl).trans_le hy) hB hp

end Span

namespace Match
variable {I : Type} [DecidableEq I] {s : I → Span} {u : Finset I} {m : ℕ}
  {L T y b : ℝ}

theorem Pairs.pad (h : Pairs s T b u m) (hy : y ≤ T) :
    Pairs (fun i => (s i).pad L y) T b u m := by
  induction h with
  | nil u => exact .nil _
  | @more u i j m hi hj h h' _ ih =>
    have hs : T ≤ (s i).len := by linarith only [h.tp,h.wide]
    have ha : (s i).len ≤ (s j).len := Span.Inside.len_le ⟨h.lo.le,h.high⟩
    apply Pairs.more hi hj _ _ ih
    · rw [Span.pad_eq (hy.trans hs),Span.pad_eq (hy.trans (hs.trans ha))]
      exact h
    · rw [Span.pad_eq (hy.trans hs),Span.pad_eq (hy.trans (hs.trans ha))]
      exact h'

end Match

/-- No length floor and no leftover comparison budget are assumed here. -/
def FreeProduction (c : Params) (θ : ℝ) (cap : ℝ := 1) : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (L B : ℝ),
    c.minLength ≤ L → 0 < B → B ≤ 1 → B ≤ cap → 1/(c.rate * B)^c.p ≤ (Fintype.card I:ℝ) →
    Game realAnswer (Interior (I := I) L) (fun ω (z : I → Span) d =>
      (∀ i, (z i).Within L ∧ (z i).Has (ω i)) ∧
      ∃ m q : ℕ, Match.Pairs z (discount L (c.rate*B)*2^q) (c.rate*B) univ m ∧
      (d:ℝ) + (∑ i, (z i).price L B θ) - m*(c.rate*B/4) ≤
        (Fintype.card I:ℝ)*(lg L+B-c.gain*(c.rate*B)))

variable {c : Params} {θ : ℝ}
theorem FreeProduction.pad {cap : ℝ} (h : FreeProduction c θ cap) (ha : Admissible c θ) (hf : FloorSafe c θ cap) :
    Production c θ cap := by
  intro I inst dec L B hL hB hB' hh hm
  let b := c.rate*B
  let y := L*b^c.p
  have hl := c.length_pos.trans_le hL
  have hb : 0 < b := mul_pos c.rate_pos hB
  have hb' : b ≤ 1/1000 := (mul_le_of_le_one_right c.rate_pos.le hB').trans ha.rate
  have ht := discount_bounds (ha.length.trans hL) hb hb'
  have hy : y ≤ discount L b := by
    apply pair_floor (d := 0) hl hb (by linarith) ha.hp (Nat.zero_le _)
      ((by positivity : 0 < L/2100).trans_le ht.1)
    rw [div_le_iff₀ ((by positivity : 0 < L/2100).trans_le ht.1),pow_zero]
    linarith only [ht.1,hl]
  have hy' : y ≤ L := hy.trans (ht.2.trans (by linarith))
  have hfloor : 2 ≤ θ*B*(L/y)^θ := by
    have he : L/y = 1/(c.rate*B)^c.p := by unfold y b;field_simp
    rw [he]
    exact hf B hB hB' hh
  apply (h I L B hL hB hB' hh hm).ret (fun z _ i => (z i).pad L y)
  intro ω _ z d hz
  obtain ⟨hw,m,q,hp,hcost⟩ := hz
  constructor
  · intro i
    obtain ⟨h₁,h₂,h₃⟩ := Span.pad_spec (hw i).1 hy'
    exact ⟨⟨h₁.1,h₁.2,(le_max_left _ _).trans_eq h₃.symm⟩,(hw i).2.mono h₂⟩
  · have hq : y ≤ discount L b * 2^q :=
      hy.trans (le_mul_of_one_le_right ((by positivity : 0 ≤ L/2100).trans ht.1)
        (one_le_pow₀ (by norm_num)))
    refine ⟨m,q,hp.pad hq,?_⟩
    have he := sum_le_sum (s := univ)
      (fun i _ => Span.pad_price (hw i).1 hy' hB.le hfloor)
    exact le_trans (sub_le_sub (add_le_add_right he _) le_rfl) hcost

theorem FreeProduction.power (h : FreeProduction c θ) (ha : Admissible c θ) (hf : FloorSafe c θ) :
    PowerSaving := (h.pad ha hf).power ha

end
end Sorting
