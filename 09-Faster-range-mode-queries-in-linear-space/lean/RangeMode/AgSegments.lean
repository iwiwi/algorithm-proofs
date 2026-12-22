module

public import RangeMode.AgDirectory

@[expose] public section

namespace RangeMode.AG
open Rule Digits

theorem sum_segments (n m : Nat) (f : VectorI) :
    sumI (n+m) f = sumI n f + sumI m (fun i => f (n+i)) := by
  induction m with
  | zero => simp [sumI]
  | succ m ih =>
    rw [←Nat.add_assoc,sumI,ih,sumI,Int.add_assoc]

theorem sum_blocks (n m : Nat) (f : VectorI) :
    sumI (n*m) f = sumI n (fun j => sumI m (fun i => f (pair m j i))) := by
  induction n with
  | zero => rw [Nat.zero_mul]; rfl
  | succ n ih => rw [Nat.succ_mul,sum_segments,ih,sumI]; rfl

theorem six_index (f : Nat → Int) :
    sumI 6 f = six (fun i j => f (3*i+j)) := by
  simp only [sumI,Int.zero_add,six]

theorem sum_fork {p s : Nat} {f u : VectorI} {v : Nat → Nat → VectorI}
    (hp : ∀ j<p, f j=u j)
    (hs : ∀ a<2, ∀ b<3, ∀ j<s, f (p+pair s (3*a+b) j)=v a b j) :
    sumI (p+6*s) f = sumI p u + six (fun a b => sumI s (v a b)) := by
  rw [sum_segments,sumI_congr hp,sum_blocks,six_index]
  apply congrArg (fun z => sumI p u + z)
  apply six_congr
  intro a ha b hb
  exact sumI_congr (hs a ha b hb)

def negate (negative : Bool) (x : Int) := if negative then -x else x

theorem negate_fork (neg : Bool) (p : Int) (v : Nat → Nat → Int) :
    negate (!neg) p + six (fun a b => negate neg (v a b)) = negate neg (six v-p) := by
  cases neg <;> simp only [six,negate,Bool.not_true,Bool.not_false,Bool.false_eq_true,
    ite_true,ite_false] <;> omega

end RangeMode.AG
