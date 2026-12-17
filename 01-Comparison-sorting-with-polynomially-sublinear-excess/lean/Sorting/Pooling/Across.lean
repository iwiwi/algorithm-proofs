module

public import Sorting.Pooling.Offers
public import Sorting.Star

@[expose] public section

/-!
# Cost of an ordinary comparison with a common pivot
-/

namespace Sorting.Pooling.Fold
open Finset

noncomputable section


open Jitter (clip side slope)

structure Across (B ν : ℝ) (s y : Span) : Prop where
  bp : 0 < B
  tiny : B ≤ 1/10^40
  shift : |ν| ≤ B
  len : 1/10^14 ≤ y.len
  cap : Ready B y
  width : s.len ≤ 1/10^18
  close : |s.mid - desired ν y| ≤ B/10^26

structure Precise (B v : ℝ) (s t : Span) : Prop where
  inside : t.Inside s
  lower : v - B/10^26 ≤ t.lo
  upper : t.hi ≤ v + B/10^26

variable {B ν v x u : ℝ} {a : Bool} {s y t : Span}
namespace Across
variable (h : Across B ν s y)
include h

theorem gap : |s.mid - y.mid| ≤ 1/10^20 := by
  have hd : |ν*y.len/2| ≤ B := by
    rw [abs_div,abs_mul,abs_of_pos y.pos,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith only [(mul_le_of_le_one_right (abs_nonneg ν) (ready_len h.cap)).trans h.shift,h.bp]
  have ht := h.close
  rw [abs_le,desired] at ht
  rw [abs_le]
  constructor <;> linarith only [ht.1,ht.2,(abs_le.mp hd).1,(abs_le.mp hd).2,h.tiny]

theorem interior (ht : t.Inside s) : y.lo+y.len/4 ≤ t.lo ∧ t.hi+y.len/4 ≤ y.hi := by
  have ha := h.gap
  have hb := h.len
  have hc := h.width
  rw [abs_le,Span.mid,Span.mid] at ha
  unfold Span.len at hb hc ⊢
  constructor <;> linarith only [ha.1,ha.2,hb,hc,ht.1,ht.2]

theorem sides (ht : t.Inside s) : y.lo < t.hi ∧ t.lo < y.hi := by
  have he := h.interior ht
  constructor <;> linarith only [he.1,he.2,t.lt,y.pos]

theorem valid (ht : t.Inside s) (a : Bool) :
    (clip y t a).Inside y ∧ y.len ≤ 4*(clip y t a).len := by
  have he := h.interior ht
  unfold Span.len at he
  cases a <;> simp only [clip,dite_eq_left (h.sides ht),ite_true,Bool.false_eq_true,ite_false,
    Span.Inside,Span.len] <;> constructor
  all_goals first | constructor <;> linarith only [he.1,he.2,t.lt] | linarith only [he.1,he.2,t.lt]

theorem ready (ht : t.Inside s) (a : Bool) : Ready B (clip y t a) :=
  sub_ready h.bp h.tiny h.cap (h.valid ht a).1 (by linarith only [h.len,h.tiny,(h.valid ht a).2])

theorem has (ht : t.Inside s) (hy : y.Has x) (hv : t.Has u) (hc : side a x u) :
    (clip y t a).Has x := by
  cases a <;> simp only [clip,dite_eq_left (h.sides ht),ite_true,Bool.false_eq_true,ite_false,
    Span.Has,side] at hc ⊢
  · exact ⟨hv.1.trans hc,hy.2⟩
  · exact ⟨hy.1,hc.trans hv.2⟩

theorem linear (ht : Precise B v s t) (a : Bool) :
    2*(clip y t a).len ≤
      (1+(slope y a*(v-s.mid)+sign a*ν+B/10^6))*y.len := by
  have he : slope y a*y.len = sign a*2 := div_mul_cancel₀ _ y.pos.ne'
  have hc := h.close
  have hm := mul_le_mul_of_nonneg_left h.len h.bp.le
  rw [abs_le,desired] at hc
  rw [add_mul,add_mul,add_mul,mul_right_comm (slope y a),he]
  cases a <;>
    simp only [clip,dite_eq_left (h.sides ht.inside),ite_true,ite_false,Bool.false_eq_true,
      sign,Span.len,Span.mid] at hc hm ⊢ <;>
    linarith only [hc.1,hc.2,hm,ht.lower,ht.upper,h.bp]

theorem slope_cap (a : Bool) : |slope y a| ≤ 2*10^14 := by
  rw [slope,abs_div,abs_of_pos y.pos,div_le_iff₀ y.pos]
  cases a <;> norm_num [Jitter.sign] <;> linarith only [h.len]

end Across


theorem quarter {z : Span} (hl : 1/10^14 ≤ y.len) (hh : y.len ≤ 4*z.len) :
    load z - load y ≤ 3*theta := by
  have hl' := load_small (show 1/10^18 ≤ y.len by linarith only [hl])
  have he : 1/z.len ≤ 4*(1/y.len) := by
    rw [←mul_div_assoc,div_le_div_iff₀ z.pos y.pos]
    linarith only [hh]
  have hv : (4:ℝ)^theta ≤ 1+2*theta :=
    power_two_bound (k := 2) (by norm_num) (by norm_num) (by norm_num [theta])
      (by norm_num [theta]) (by norm_num [theta])
  have ha := Real.rpow_le_rpow (one_div_pos.mpr z.pos).le he (by norm_num [theta] : 0 ≤ theta)
  rw [Real.mul_rpow (by norm_num) (one_div_pos.mpr y.pos).le] at ha
  have ht := ha.trans (mul_le_mul_of_nonneg_right hv
    (Real.rpow_pos_of_pos (one_div_pos.mpr y.pos) theta).le)
  change load z ≤ (1+2*theta)*load y at ht
  unfold theta at *
  linarith only [ht,hl']

theorem Across.cost (h : Across B ν s y) (ht : Precise B v s t) (a : Bool) :
    (1+((clip y t a).fee B theta-y.fee B theta)-B/12500)*Real.log 2 ≤
      slope y a*(v-s.mid)+sign a*ν := by
  have hc := cost_le (d := 1) y.pos (clip y t a).pos
    (by rw [pow_one];exact h.linear ht a)
  have hd := mul_le_mul_of_nonneg_left (quarter h.len (h.valid ht.inside a).2) h.bp.le
  have he := mul_le_mul_of_nonneg_right hd ln_positive.le
  rw [Nat.cast_one] at hc
  unfold Span.fee Span.price
  unfold load at he
  rw [show theta = (1:ℝ)/40000 by norm_num [theta]] at he ⊢
  linarith only [he,hc,mul_le_mul_of_nonneg_right ln2_half h.bp.le,h.bp]


end
end Sorting.Pooling.Fold
