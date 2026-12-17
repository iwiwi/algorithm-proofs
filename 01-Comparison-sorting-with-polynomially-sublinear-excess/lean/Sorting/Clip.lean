module

public import Sorting.Search

@[expose] public section

/-!
# Comparing an ordinary item to a shared pivot

The requested answer is `dir`. The actual comparison reports `below`.
Only the final small interval containing the pivot is needed.
-/

namespace Sorting.Jitter
noncomputable section

def sign (a : Bool) : ℝ := if a then 1 else -1
def slope (y : Span) (below : Bool) := sign below * 2 / y.len
def aim (ν : ℝ) (dir : Bool) (y : Span) := y.mid + sign dir * ν * y.len/2
def agrees (dir below : Bool) : ℝ := if below = dir then 1 else 0
def side (below : Bool) (x v : ℝ) := if below then x ≤ v else v ≤ x

def clip (y t : Span) (below : Bool) : Span :=
  if h : y.lo < t.hi ∧ t.lo < y.hi then
    if below then ⟨y.lo,t.hi,h.1⟩ else ⟨t.lo,y.hi,h.2⟩
  else y

structure Cross (ν : ℝ) (dir : Bool) (s y : Span) : Prop where
  pos : 0 < ν
  small : ν ≤ 1/1000000
  len : 1/10000 ≤ y.len
  cap : y.len ≤ 1
  width : s.len ≤ 1/1000000
  close : |s.mid - aim ν dir y| ≤ ν/10000000

structure At (ν v : ℝ) (s t : Span) : Prop where
  inside : t.Inside s
  lower : v - ν/10000000 ≤ t.lo
  upper : t.hi ≤ v + ν/10000000

variable {ν v x u : ℝ} {dir a : Bool} {s y t : Span}

theorem aim_bound (hp : 0 ≤ ν) (hy : y.len ≤ 1) (dir : Bool) :
    |aim ν dir y - y.mid| ≤ ν := by
  rw [aim,add_sub_cancel_left,abs_div,abs_mul,abs_mul,abs_of_nonneg hp,abs_of_pos y.pos,
    show |sign dir| = 1 by cases dir <;> norm_num [sign],one_mul]
  norm_num
  linarith only [mul_le_of_le_one_right hp hy,hp]

theorem Cross.gap (h : Cross ν dir s y) : |s.mid - y.mid| ≤ 1/100000 := by
  rw [← sub_add_sub_cancel s.mid (aim ν dir y)]
  apply (abs_add_le _ _).trans
  linarith only [h.close,aim_bound h.pos.le h.cap dir,h.small]

theorem Cross.interior (h : Cross ν dir s y) (ht : t.Inside s) :
    y.lo+1/40000 ≤ t.lo ∧ t.hi+1/40000 ≤ y.hi := by
  have ha := h.gap
  have hb := h.len
  have hc := h.width
  rw [abs_le,Span.mid,Span.mid] at ha
  rw [Span.len] at hb hc
  constructor <;> linarith only [ha.1,ha.2,hb,hc,ht.1,ht.2]

theorem Cross.sides (h : Cross ν dir s y) (ht : t.Inside s) :
    y.lo < t.hi ∧ t.lo < y.hi := by
  have he := h.interior ht
  constructor <;> linarith only [he.1,he.2,t.lt]

theorem Cross.valid (h : Cross ν dir s y) (ht : t.Inside s) (a : Bool) :
    (clip y t a).Inside y ∧ 1/40000 ≤ (clip y t a).len := by
  have he := h.interior ht
  cases a <;> simp only [clip,dite_eq_left (h.sides ht),ite_true,Bool.false_eq_true,ite_false,
    Span.Inside,Span.len] <;> constructor
  all_goals first | constructor <;> linarith only [he.1,he.2,t.lt] | linarith only [he.1,he.2,t.lt]

theorem Cross.has (h : Cross ν dir s y) (ht : t.Inside s) (hy : y.Has x)
    (hv : t.Has u) (hc : side a x u) : (clip y t a).Has x := by
  cases a <;> simp only [clip,dite_eq_left (h.sides ht),ite_true,Bool.false_eq_true,ite_false,
    Span.Has,side] at hc ⊢
  · exact ⟨hv.1.trans hc,hy.2⟩
  · exact ⟨hy.1,hc.trans hv.2⟩

theorem Cross.ends (h : Cross ν dir s y) (ht : At ν v s t) :
    if dir then (clip y t dir).lo = y.lo ∧ |(clip y t dir).hi - v| ≤ ν/10000000
    else (clip y t dir).hi = y.hi ∧ |(clip y t dir).lo - v| ≤ ν/10000000 := by
  cases dir <;> simp only [clip,dite_eq_left (h.sides ht.inside),ite_true,
    Bool.false_eq_true,ite_false,true_and,abs_le] <;>
    constructor <;> linarith only [ht.lower,ht.upper,t.lt]

theorem slope_cap (h : 1/10000 ≤ y.len) (a : Bool) : |slope y a| ≤ 20000 := by
  rw [slope,abs_div,abs_of_pos y.pos,div_le_iff₀ y.pos]
  cases a <;> norm_num [sign] <;> linarith only [h]

theorem Cross.linear (h : Cross ν dir s y) (ht : At ν v s t) (a : Bool) :
    2*(clip y t a).len ≤
      (1+slope y a*(v-s.mid) + ν*(2*agrees dir a-1)+ν/16)*y.len := by
  have he : slope y a*y.len = sign a*2 := div_mul_cancel₀ _ y.pos.ne'
  have hc := h.close
  have hd := h.len
  have hm := mul_le_mul_of_nonneg_left hd h.pos.le
  rw [abs_le,aim] at hc
  rw [add_mul,add_mul,add_mul,mul_right_comm (slope y a),he]
  cases a <;> cases dir <;>
    simp only [clip,dite_eq_left (h.sides ht.inside),ite_true,ite_false,Bool.false_eq_true,
      Bool.true_eq_false,sign,agrees,Span.len,Span.mid] at hc hm ⊢ <;>
    linarith only [hc.1,hc.2,hm,ht.lower,ht.upper,h.pos]

end
end Sorting.Jitter
