module

public import Sorting.Moment

@[expose] public section

/-!
# Physical intervals, reflections and polynomial lower length bounds
-/

namespace Sorting
noncomputable section

structure Span where
  lo : ℝ
  hi : ℝ
  lt : lo < hi

namespace Span

variable (s : Span) {t u : Span}

def len := s.hi - s.lo
def mid := (s.lo + s.hi)/2
def Has (x : ℝ) := s.lo ≤ x ∧ x ≤ s.hi
def Inside (t : Span) := t.lo ≤ s.lo ∧ s.hi ≤ t.hi
def rev : Span := ⟨-s.hi,-s.lo,neg_lt_neg s.lt⟩
def ticket (mark : Option ℕ := none) : Ticket := ⟨s.lo,s.len,mark⟩

theorem pos : 0 < s.len := sub_pos.mpr s.lt
@[simp] theorem end_eq : s.lo + s.len = s.hi := by simp [len]
@[simp] theorem rev_len : s.rev.len = s.len := by simp only [len,rev,neg_sub_neg]
@[simp] theorem rev_rev : s.rev.rev = s := by simp [rev]
theorem rev_has {x : ℝ} (h : s.Has x) : s.rev.Has (-x) := ⟨neg_le_neg h.2,neg_le_neg h.1⟩
theorem refl : s.Inside s := ⟨le_rfl,le_rfl⟩

variable {s}

theorem Inside.rev (h : s.Inside t) : s.rev.Inside t.rev :=
  ⟨neg_le_neg h.2,neg_le_neg h.1⟩
theorem Inside.trans (h : s.Inside t) (h' : t.Inside u) : s.Inside u :=
  ⟨h'.1.trans h.1,h.2.trans h'.2⟩
theorem Inside.len_le (h : s.Inside t) : s.len ≤ t.len := sub_le_sub h.2 h.1
theorem Has.mono {x : ℝ} (h : s.Has x) (hi : s.Inside t) : t.Has x :=
  ⟨hi.1.trans h.1,h.2.trans hi.2⟩

end Span

namespace Box

def xs (A : Box) : Span := ⟨A.xl,A.xu,A.xlt⟩
def ys (A : Box) : Span := ⟨A.yl,A.yu,A.ylt⟩

@[simp] theorem xs_len (A : Box) : A.xs.len = A.wx := rfl
@[simp] theorem ys_len (A : Box) : A.ys.len = A.wy := rfl

theorem Has.proj {A : Box} {x y : ℝ} (h : A.Has x y) : A.xs.Has x ∧ A.ys.Has y :=
  ⟨⟨h.1,h.2.1⟩,h.2.2.1,h.2.2.2.1⟩

theorem Inside.proj {A B : Box} (h : A.Inside B) : A.xs.Inside B.xs ∧ A.ys.Inside B.ys :=
  ⟨⟨h.1,h.2.1⟩,h.2.2⟩

end Box

theorem lg_le_iff {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    lg x ≤ lg y ↔ x ≤ y := Real.logb_le_logb (by norm_num) hx hy

theorem lg_mul {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    lg (x*y) = lg x + lg y := Real.logb_mul hx.ne' hy.ne'

theorem lg_div {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    lg (x/y) = lg x - lg y := Real.logb_div hx.ne' hy.ne'

theorem lg_pow {x : ℝ} (k : ℕ) : lg (x^k) = k*lg x := Real.logb_pow _ _ _

theorem lg_inv {x : ℝ} : lg (1/x) = -lg x := by simp [lg,Real.logb,neg_div]

theorem lg_small {b : ℝ} (hb : 0 < b) (hb' : b ≤ 1/2) : 1 ≤ -lg b := by
  rw [← lg_inv]
  have h : (2:ℝ)^1 ≤ 1/b := (le_div_iff₀ hb).mpr (by linarith)
  simpa only [lg_two_pow,Nat.cast_one] using lg_mono (by norm_num : (0:ℝ)<2^1) h

theorem length_floor {b L x : ℝ} {p : ℕ} (hb : 0 < b) (hL : 0 < L) (hx : 0 < x)
    (h : lg (L/x) ≤ p * (-lg b)) : L*b^p ≤ x := by
  rw [← lg_le_iff (by positivity) hx,lg_mul hL (by positivity),lg_pow]
  rw [lg_div hL hx] at h
  linarith

theorem pair_floor {L b x : ℝ} {p d : ℕ} (hL : 0 < L) (hb : 0 < b) (hb' : b ≤ 1/2)
    (hp : 2^24 ≤ p) (hd : d ≤ Box.fuel (b/2^20)) (hx : 0 < x)
    (hw : L/x ≤ 16384*(25:ℝ)^d) : L*b^p ≤ x := by
  have hn := lg_small hb hb'
  have hf := Box.fuel_bound (show 0 < b/2^20 by positivity)
  rw [lg_inv,lg_div hb (by positivity),lg_two_pow] at hf
  push_cast at hf
  rw [max_eq_right (by linarith)] at hf
  have h' := (show (d:ℝ) ≤ ↑(Box.fuel (b/2^20)) by exact_mod_cast hd).trans hf
  have hh : (16384:ℝ)*25^d ≤ (2:ℝ)^14 * ((2:ℝ)^10)^d :=
    mul_le_mul (by norm_num) (pow_le_pow_left₀ (by norm_num) (by norm_num) d)
      (by positivity) (by positivity)
  have he := lg_mono (div_pos hL hx) (hw.trans hh)
  rw [lg_mul (by positivity) (by positivity),lg_pow (x := (2:ℝ)^10) d,lg_two_pow,lg_two_pow] at he
  push_cast at he
  have hp' : (2:ℝ)^24 ≤ (p:ℝ) := by exact_mod_cast hp
  apply length_floor hb hL hx
  linarith only [he,h',hn,mul_le_mul_of_nonneg_right hp' (show 0 ≤ -lg b by linarith)]

end
end Sorting
