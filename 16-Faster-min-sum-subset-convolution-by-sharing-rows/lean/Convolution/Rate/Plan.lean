module

public import Convolution.Rate.Work

@[expose] public section
set_option autoImplicit false

/-!
## A reusable contract for one split

The dense computation and corrections use the seven numerical allowances
below. The choice of a cover and the origin of the ranks are immaterial
at this level. Proofs of the inequalities are erased. The executable inputs
are just ranks, lengths and the number of bits to save.
-/

namespace MSSC

structure SplitPlan where
  n : Nat
  m : Nat
  d : Nat
  k : Nat
  A : Nat
  B : Nat
  C : Nat
  x : Nat
  y : Nat
  z : Nat
  s : Nat
  budget : Nat
  boost : Nat
  bias : Bias
  dim : m+d=n
  pre : A+B+C=m
  post : k+z=d
  inside : x+y=k
  left_pos : 0 < bias.leftFactors.left ∧ 0 < bias.leftFactors.right ∧ 0 < bias.leftFactors.absent
  move_pos : 0 < bias.moveFactors.left ∧ 0 < bias.moveFactors.right ∧ 0 < bias.moveFactors.absent
  front_le : front m d ≤ budget
  low : 2^m*2^d*2^k ≤ budget
  fixed : 2^m*(binom d k*2^k)*2^k ≤ budget
  dense : (binom m B*2^(m-B))*2^d*2^s ≤ budget
  right : 5^m*2^d*binom k x ≤ budget*2^s*2^m
  left : bias.leftFactors.gross^m*(binom d k*binom k x)*binom k x ≤
    budget*2^s*(2^m*bias.leftFactors.weight A B C)
  phase : bias.moveFactors.gross^m*(binom d k*binom k x) ≤
    budget*2^s*(2^m*bias.moveFactors.weight A B C)

def Profile.spec (t : Profile) : SplitPlan :=
  ⟨t.n,t.m,t.d,t.k,t.A,t.B,t.C,t.x,t.y,t.z,t.s,baseRate t,chartRate t / peakRate t.n,t.bias,t.dim,rfl,rfl,rfl,
    t.band.left_pos,t.band.move_pos,t.front_le,t.low,t.fixed,t.dense,t.right,t.left,t.phase⟩

namespace SplitPlan
variable (t : SplitPlan)

def p := t.A+t.B
def choices := binom t.k t.x
def capacity := t.choices.log2
def address (e : Nat) := e-t.s
def rowCount := binom t.m t.B * 2^(t.m-t.B)
def suffixCount := binom t.d t.k * t.choices
def scale (v : Factors) := 2^t.m*v.weight t.A t.B t.C
def middle := factor t.capacity*t.budget
def chartRate := factor t.capacity*t.middle

theorem k_d : t.k ≤ t.d := by have := t.post; omega
theorem d_le : t.d ≤ t.n := by have := t.dim; omega
theorem choices_pos : 0 < t.choices := binom_pos (by have := t.inside; omega)
theorem capacity_lo : 2^t.capacity ≤ t.choices :=
  Nat.log2_self_le (Nat.ne_of_gt t.choices_pos)
theorem capacity_hi : t.choices < 2^(t.capacity+1) := Nat.lt_log2_self
theorem capacity_le : t.capacity ≤ t.k :=
  (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (Nat.le_trans t.capacity_lo (binom_le ..))
theorem scale_pos {v : Factors} (h : 0 < v.left ∧ 0 < v.right ∧ 0 < v.absent) :
    0 < t.scale v :=
  Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.mul_pos
    (Nat.mul_pos (Nat.pow_pos h.1) (Nat.pow_pos h.2.1)) (Nat.pow_pos h.2.2))

theorem cube_base : 2^t.n ≤ t.budget := by
  rw [← t.dim,Nat.pow_add]
  exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _)) t.front_le
theorem base_pos : 0 < t.budget := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) t.cube_base
theorem baseRate_middle : t.budget ≤ t.middle := Nat.le_mul_of_pos_left _ (factor_pos _)
theorem middle_le : t.middle ≤ t.chartRate := Nat.le_mul_of_pos_left _ (factor_pos _)
theorem baseRate_le : t.budget ≤ t.chartRate := Nat.le_trans t.baseRate_middle t.middle_le
theorem cube_cost : 2^t.n ≤ t.chartRate := Nat.le_trans t.cube_base t.baseRate_le

end SplitPlan

variable {I J A B : Type} [Model A] [Model B] {n : I → Nat} {x : I → A}

structure Configured (n : I → Nat) (x : I → A) (t : I → SplitPlan) where
  N : Param n x (fun i => (t i).n)
  m : Param n x (fun i => (t i).m)
  d : Param n x (fun i => (t i).d)
  k : Param n x (fun i => (t i).k)
  left : Param n x (fun i => (t i).A)
  right : Param n x (fun i => (t i).B)
  xRank : Param n x (fun i => (t i).x)
  s : Param n x (fun i => (t i).s)
  baseSize : Small n (fun i => (t i).budget)

def Planned.configure {t : I → Profile} (h : Planned n x t) :
    Configured n x (fun i => (t i).spec) :=
  ⟨h.N,h.m,h.d,h.k,h.left,h.right,h.xRank,h.s,h.baseSize⟩

namespace Configured
variable {t : I → SplitPlan}

def pull (h : Configured n x t) (f : J → I) :
    Configured (fun i => n (f i)) (fun i => x (f i)) (fun i => t (f i)) :=
  ⟨h.N.pull f,h.m.pull f,h.d.pull f,h.k.pull f,h.left.pull f,h.right.pull f,
   h.xRank.pull f,h.s.pull f,h.baseSize.reindex f⟩

def attach (h : Configured n x t) (v : I → B) : Configured n (fun i => (x i,v i)) t :=
  ⟨h.N.attach _,h.m.attach _,h.d.attach _,h.k.attach _,h.left.attach _,h.right.attach _,
   h.xRank.attach _,h.s.attach _,h.baseSize⟩

def member (h : Configured n x t) (v : I → List B) :
    Configured (fun z : AtList v => n z.1) (fun z => (x z.1,z.2.val)) (fun z => t z.1) :=
  (h.pull Sigma.fst).attach _

def p (h : Configured n x t) : Param n x (fun i => (t i).p) := h.left.add h.right
def capacity (h : Configured n x t) : Param n x (fun i => (t i).capacity) := by
  have e := (h.k.binom h.xRank).bitSize.sub (.const _ 2)
  simp only [bits,Nat.add_sub_cancel] at e
  exact e

theorem midSize (h : Configured n x t) : Small n (fun i => (t i).middle) :=
  h.capacity.span.pow2.small.mul h.baseSize
theorem rateSize (h : Configured n x t) : Small n (fun i => (t i).chartRate) :=
  h.capacity.span.pow2.small.mul h.midSize

def cubeBase (h : Configured n x t) : Batch n x (fun i => cube (t i).n) (fun i => (t i).budget) :=
  (h.N.fast.cube h.N.poly).grow (.by_le fun _ => SplitPlan.cube_base _)
def chartCube (h : Configured n x t) :
    Batch n x (fun i => cube (t i).n) (fun i => (t i).chartRate) :=
  h.cubeBase.grow (.by_le fun _ => SplitPlan.baseRate_le _)
def cellsBase {k : I → Nat} (h : Configured n x t) (g : Known n x k) :
    Batch n x (fun i => cells (t i).m (t i).d (k i)) (fun i => (t i).budget) :=
  (cells_work h.m h.d g).grow (.by_le fun _ => SplitPlan.front_le _)

end Configured
end MSSC
