module

public import Sorting.Pooling.Lattice

@[expose] public section

/-!
# Counting points and their first moment
-/

namespace Sorting.Pooling
open Finset

noncomputable section


open scoped Classical
namespace Pt

def segment (h a b : ℝ) := univ.filter (fun p : Pt h => a ≤ p.x ∧ p.x < b)
def rounded (h a : ℝ) := (⌈a/h⌉₊:ℝ)*h

variable {h a b : ℝ} {p : Pt h}

@[simp] theorem in_segment : p ∈ segment h a b ↔ a ≤ p.x ∧ p.x < b := by simp [segment]

theorem rounded_bounds (hh : 0 < h) (ha : 0 ≤ a) : a ≤ rounded h a ∧ rounded h a ≤ a+h := by
  have he := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (div_nonneg ha hh.le)).le hh.le
  rw [add_mul,div_mul_cancel₀ _ hh.ne',one_mul] at he
  exact ⟨(div_le_iff₀ hh).mp (Nat.le_ceil _),he⟩

theorem segment_sum (hh : 0 < h) (hb : b ≤ 1) (f : ℝ → ℝ) :
    ∑ p ∈ segment h a b, f p.x = ∑ i ∈ Ico ⌈a/h⌉₊ ⌈b/h⌉₊, f ((i:ℝ)*h) := by
  apply sum_bij (fun p _ => p.idx.val)
  · intro p hp
    rw [mem_Ico,Nat.ceil_le,Nat.lt_ceil,div_le_iff₀ hh,lt_div_iff₀ hh]
    exact in_segment.mp hp
  · intro p _ q _ he
    exact ext hh (by rw [x,x,he])
  · intro i hi
    have hu := (mem_Ico.mp hi).2.trans_le (Nat.ceil_mono (div_le_div_of_nonneg_right hb hh.le))
    rw [mem_Ico,Nat.ceil_le,Nat.lt_ceil,div_le_iff₀ hh,lt_div_iff₀ hh] at hi
    exact ⟨⟨⟨i,hu⟩⟩,in_segment.mpr hi,rfl⟩
  · intros; rfl

theorem count_eq (hh : 0 < h) (hab : a ≤ b) (hb : b ≤ 1) :
    (segment h a b).card*h = rounded h b - rounded h a := by
  have he := segment_sum (a := a) hh hb (fun _ => h)
  have hu := Nat.ceil_mono (div_le_div_of_nonneg_right hab hh.le)
  simp only [sum_const,nsmul_eq_mul,Nat.card_Ico,Nat.cast_sub hu,sub_mul] at he
  exact he

theorem amount (hh : 0 < h) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    b-a-h ≤ (segment h a b).card*h ∧ (segment h a b).card*h ≤ b-a+h := by
  rw [count_eq hh hab hb]
  obtain ⟨ha₁,ha₂⟩ := rounded_bounds hh ha
  obtain ⟨hb₁,hb₂⟩ := rounded_bounds hh (ha.trans hab)
  constructor <;> linarith

theorem first_sum (h : ℝ) (n : ℕ) :
    ∑ i ∈ range n, (i:ℝ)*h = (n:ℝ)*((n:ℝ)-1)*h/2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih,Nat.cast_succ];ring

theorem moment (hh : 0 < h) (hab : a ≤ b) (hb : b ≤ 1) :
    (∑ p ∈ segment h a b, p.x)*h =
      ((segment h a b).card*h)*((rounded h a + rounded h b - h)/2) := by
  rw [count_eq hh hab hb,segment_sum hh hb (fun x => x),
    sum_Ico_eq_sub _ (Nat.ceil_mono (div_le_div_of_nonneg_right hab hh.le)),
    first_sum,first_sum,rounded,rounded]
  ring

theorem count_above (hh : 0 < h) (a b : ℝ) (he : a ≤ b) :
    ((univ.filter fun p : Pt h => a ≤ p.x ∧ p.x ≤ b).card:ℝ)*h ≤ b-a+h := by
  let u := univ.filter fun p : Pt h => a ≤ p.x ∧ p.x ≤ b
  have hi : Function.Injective (fun p : Pt h => p.idx.val) :=
    fun _ _ h₁ => ext hh (by dsimp only at h₁;rw [x,x,h₁])
  have hu (i : ℕ) (hi : i ∈ u.image fun p => p.idx.val) : a/h ≤ (i:ℝ) ∧ (i:ℝ) ≤ b/h := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
    rw [div_le_iff₀ hh,le_div_iff₀ hh];exact (mem_filter.mp hp).2
  have hv := mul_le_mul_of_nonneg_right
    (count_naturals (div_le_div_of_nonneg_right he hh.le) hu) hh.le
  rw [card_image_of_injective _ hi,add_mul,sub_mul,div_mul_cancel₀ _ hh.ne',
    div_mul_cancel₀ _ hh.ne',one_mul] at hv
  exact hv


theorem affine (hh : 0 < h) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (f : ℝ → ℝ)
    (s t : ℝ) {v : ℝ} (hv : 0 ≤ v) (he : ∀ x, a ≤ x → x < b → s*x+t ≤ f x)
    (hd : ∀ y, a+b-h ≤ 2*y → 2*y ≤ a+b+h → v ≤ s*y+t) :
    (b-a-h)*v ≤ ∑ p ∈ segment h a b, h*f p.x := by
  have hu := (amount hh ha hab hb).1
  have h₁ := rounded_bounds hh ha
  have h₂ := rounded_bounds hh (ha.trans hab)
  have hw := hd ((rounded h a + rounded h b - h)/2) (by linarith) (by linarith)
  have hc := mul_le_mul hu hw hv (by positivity)
  apply le_trans _ (sum_le_sum (s := segment h a b) (fun p hp =>
    mul_le_mul_of_nonneg_left (he _ (in_segment.mp hp).1 (in_segment.mp hp).2) hh.le))
  rw [←mul_sum,sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul]
  linarith only [hc,congrArg (fun x : ℝ => s*x) (moment hh hab hb)]

theorem segment_union {d : ℝ} (ha : a ≤ b) (hb : b ≤ d) (h : ℝ) :
    segment h a b ∪ segment h b d = segment h a d := by
  ext p
  simp only [mem_union,in_segment]
  constructor
  · rintro (⟨h₁,h₂⟩|⟨h₁,h₂⟩)
    · exact ⟨h₁,h₂.trans_le hb⟩
    · exact ⟨ha.trans h₁,h₂⟩
  · rintro ⟨h₁,h₂⟩
    rcases lt_or_ge p.x b with h|h
    · exact Or.inl ⟨h₁,h⟩
    · exact Or.inr ⟨h,h₂⟩

theorem sep {d e : ℝ} (h₀ : b ≤ d) (h : ℝ) : Disjoint (segment h a b) (segment h d e) :=
  disjoint_left.mpr fun _ hp hp' => (in_segment.mp hp).2.not_ge (h₀.trans (in_segment.mp hp').1)

theorem split_sum {d : ℝ} (ha : a ≤ b) (hb : b ≤ d) (h : ℝ) (w : Pt h → ℝ) :
    ∑ i ∈ segment h a d, w i = (∑ i ∈ segment h a b, w i)+∑ i ∈ segment h b d, w i := by
  rw [←segment_union ha hb h,sum_union (sep le_rfl h)]


end Pt

end
end Sorting.Pooling
