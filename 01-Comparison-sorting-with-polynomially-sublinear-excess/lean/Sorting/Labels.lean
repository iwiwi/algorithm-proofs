module

public import Sorting.Route

@[expose] public section

/-!
# The stock of partially completed requests

Each item has a single label. A price attached to a label measures how
much extra cost was allowed on producing that item. The next operation
on it must recover that price.
-/

namespace Sorting.Stock
noncomputable section
open Finset Tourney

inductive Tag where
  | raw
  | pivot (i : ℕ)
  | entry (a : Bool) (x : Key)
  | whole (a : Bool) (x : Key)
  | half (a : Bool) (x : Key)
  | goal (a : Bool) (x : Key)
  | spent
  deriving DecidableEq

def fourth : ℝ := 1/500
def third : ℝ := fourth/50000
def second : ℝ := third/50000
def first : ℝ := second*credit false/2
def base : ℝ := first*credit true/2

def cost : Tag → ℝ
  | .raw => base
  | .pivot _ | .entry _ _ => first
  | .whole _ _ => second
  | .half _ _ => third
  | .goal _ _ => fourth
  | .spent => 0

def rank : Tag → ℕ
  | .raw => 5
  | .entry _ _ => 4
  | .whole _ _ => 3
  | .half _ _ => 2
  | .pivot _ => 1
  | .goal _ _ | .spent => 0

def before (a dir : Bool) (x : Key) := if dir then Tag.whole a x else Tag.half a x
def after (a dir : Bool) (x : Key) := if dir then Tag.half a x else Tag.goal a x
def src (dir : Bool) := if dir then second else third
def dst (dir : Bool) := if dir then third else fourth

theorem fourth_p : 0 < fourth := by norm_num [fourth]
theorem third_p : 0 < third := div_pos fourth_p (by norm_num)
theorem second_p : 0 < second := div_pos third_p (by norm_num)
theorem first_p : 0 < first := div_pos (mul_pos second_p (credit_pos false)) (by norm_num)
theorem base_p : 0 < base := div_pos (mul_pos first_p (credit_pos true)) (by norm_num)
theorem c12 : first ≤ second := by
  rw [first]
  linarith only [mul_le_of_le_one_right second_p.le (credit_le false),second_p]
theorem c23 : second ≤ third := by rw [second];linarith only [third_p]
theorem c34 : third ≤ fourth := by rw [third];linarith only [fourth_p]
theorem c01 : base ≤ first := by
  rw [base]
  linarith only [mul_le_of_le_one_right first_p.le (credit_le true),first_p]
theorem c04 : base ≤ fourth := c01.trans (c12.trans (c23.trans c34))
theorem cmax (t : Tag) : cost t ≤ fourth := by
  cases t <;> simp only [cost] <;> linarith only [c04,c12,c23,c34,fourth_p]
theorem cmax1 : fourth ≤ 1 := by norm_num [fourth]
theorem before_cost (a dir : Bool) (x : Key) : cost (before a dir x) = src dir := by
  cases dir <;> rfl
theorem after_cost (a dir : Bool) (x : Key) : cost (after a dir x) = dst dir := by
  cases dir <;> rfl
theorem src_le (dir : Bool) : first ≤ src dir := by
  cases dir
  · exact c12.trans c23
  · exact c12
theorem dst_max (dir : Bool) : dst dir ≤ fourth := by cases dir;exact le_rfl;exact c34
theorem src_p (dir : Bool) : 0 < src dir := first_p.trans_le (src_le _)
theorem dst_eq (dir : Bool) : dst dir = 50000 * src dir := by
  cases dir
  · change fourth = 50000 * third
    rw [third];ring
  · change third = 50000 * second
    rw [second];ring
theorem before_rank (a dir : Bool) (x : Key) : 1 < rank (before a dir x) := by
  cases dir <;> simp [before,rank]
theorem rank_step (a dir : Bool) (x y : Key) :
    rank (after a dir y) < rank (before a dir x) := by
  cases dir <;> simp [after,before,rank]

structure Spec where
  h : Layout
  B : ℝ
  θ : ℝ
  H : ℕ
  J : ℕ
  g : ℝ
  m : ℕ
  K : ℕ
  top : ℕ
  group : ℕ
  cap : ℕ

namespace Spec
variable (c : Spec)

def β (p : Tag) := c.h.b * cost p
def ν (dir : Bool) := (9/4)*c.h.b*src dir
def q (dir : Bool) := c.h.b*dst dir/2
def η := 1/(c.group:ℝ)

def correct : Tag → Span → Prop
  | .raw, y => y.lo = 0 ∧ y.hi = 1
  | .pivot i, y => i ∈ Lines.usable c.H ∧ y.lo = 0 ∧ Lines.Pivot c.H i c.g y.hi
  | .entry a x, y => x ∈ c.h.keys ∧ c.h.Entry a x y
  | .whole a x, y => x ∈ c.h.keys ∧ c.h.Whole a x y
  | .half a x, y => x ∈ c.h.keys ∧ c.h.Half a x y
  | .goal a x, y => x ∈ c.h.keys ∧ c.h.Done a x y
  | .spent, _ => True

theorem correct_before (a dir : Bool) (x : Key) (y : Span) :
    c.correct (before a dir x) y ↔ x ∈ c.h.keys ∧ c.h.source a dir x y := by
  cases dir <;> rfl

theorem correct_after (hd : c.h.direct = false) (a dir : Bool) (x : Key) (y : Span) :
    c.correct (after a dir x) y ↔ x ∈ c.h.keys ∧ c.h.result a dir x y := by
  cases dir
  · simp [after,correct,Layout.Done,hd,Layout.result]
  · rfl

theorem νp (dir : Bool) : 0 < c.ν dir := mul_pos (mul_pos (by norm_num) c.h.bp) (src_p dir)
theorem small_bias (dir : Bool) : 2*c.ν dir ≤ c.q dir/5200 := by
  rw [ν,q,dst_eq]
  linarith only [mul_pos c.h.bp (src_p dir)]

theorem νq (dir : Bool) : c.ν dir ≤ c.q dir :=
  by linarith only [c.νp dir,c.small_bias dir]

theorem q_max (dir : Bool) : c.q dir ≤ c.h.b := by
  rw [q]
  linarith only [c.h.bp,mul_le_of_le_one_right c.h.bp.le ((dst_max dir).trans cmax1)]

end Spec
end
end Sorting.Stock
