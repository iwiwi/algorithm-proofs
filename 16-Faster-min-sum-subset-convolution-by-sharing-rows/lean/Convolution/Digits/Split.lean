module

public import Convolution.Heavy.Compose

@[expose] public section
set_option autoImplicit false

/-! Split a nonnegative digit by Euclidean division by a power of two.
The low part is evaluated by subtraction and shifts in the program. -/

namespace MSSC.Heavy

def takeHalf (high : Bool) (w : Nat) (a : Int) :=
  if high then a/(2:Int)^w else a%(2:Int)^w

def halfWidth (high : Bool) (w : Nat) :=
  if high then w-w/2 else w/2

def halfTable (high : Bool) (d w : Nat) (f : Table) :=
  support (cube d) fun s => takeHalf high (w/2) (f s)

theorem half_range (high : Bool) (d w : Nat) (f : Table)
    (h : ∀ s, 0 ≤ f s ∧ f s < (2:Int)^w) (s : Mask) :
    0 ≤ halfTable high d w f s ∧ halfTable high d w f s < (2:Int)^halfWidth high w := by
  by_cases e : s ∈ cube d
  · rw [halfTable,support_on _ e]
    have hp : 0 < (2:Int)^(w/2) := Int.pow_pos (by decide)
    cases high
    · exact ⟨Int.emod_nonneg _ (Int.ne_of_gt hp),Int.emod_lt_of_pos _ hp⟩
    · refine ⟨Int.ediv_nonneg (h s).1 (Int.le_of_lt hp),(Int.ediv_lt_iff_lt_mul hp).mpr ?_⟩
      rw [halfWidth,ite_eq_left rfl,← Int.pow_add,Nat.sub_add_cancel (Nat.div_le_self ..)]
      exact (h s).2
  · rw [halfTable,support_off _ e]; exact ⟨Int.le_refl _,Int.pow_pos (by decide)⟩

namespace Digit

def half (q : Digit) (high : Bool) : Digit :=
  ⟨q.n,halfWidth high q.w,halfTable high q.n q.w q.X,halfTable high q.n q.w q.Y,
    half_range high q.n q.w q.X q.left,half_range high q.n q.w q.Y q.right⟩

theorem split (q : Digit) : Join q (q.half true) (q.half false) := by
  have e (f : Table) (s : Mask) (hs : s ∈ cube q.n) :
      f s = halfTable true q.n q.w f s * (2:Int)^(q.w/2) + halfTable false q.n q.w f s := by
    simp only [halfTable,support_on _ hs,takeHalf,Bool.false_eq_true,↓reduceIte,Int.emod_def]
    rw [Int.mul_comm]
    omega
  exact ⟨rfl,rfl,(Nat.sub_add_cancel (Nat.div_le_self ..)).symm,e q.X,e q.Y⟩

def node (q : Digit) : Nat → Nat → Digit
  | 0, _ => q
  | j+1, i => (q.node j (i/2)).half (decide (i%2=0))

theorem children (q : Digit) (j i : Nat) :
    Join (q.node j i) (q.node (j+1) (2*i)) (q.node (j+1) (2*i+1)) := by
  rw [node,node,show 2*i/2=i by omega,show (2*i+1)/2=i by omega,
    show 2*i%2=0 by omega, show (2*i+1)%2=1 by omega]
  exact split _

@[simp] theorem node_dim (q : Digit) (j i : Nat) : (q.node j i).n = q.n := by
  induction j generalizing i with
  | zero => rfl
  | succ j ih => exact ih (i/2)

theorem node_width {q : Digit} {u t : Nat} (h : q.w=2^t*u)
    {j : Nat} (hj : j ≤ t) (i : Nat) : (q.node j i).w = 2^(t-j)*u := by
  induction j generalizing i with
  | zero => exact h
  | succ j ih =>
    rw [node]
    change halfWidth _ (q.node j (i/2)).w = _
    have hw : 2^(t-j)*u = 2^(t-(j+1))*u*2 := by
      rw [show t-j = t-(j+1)+1 by omega,Nat.pow_succ,Nat.mul_right_comm]
    rw [ih (by omega),hw]
    unfold halfWidth
    split <;> omega

end Digit
end MSSC.Heavy
