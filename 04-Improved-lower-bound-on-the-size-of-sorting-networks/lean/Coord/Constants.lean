module

public import Coord.Role

/-! # Local inequalities with no variable prices -/
@[expose] public section
namespace Coordinated
namespace Estimates
open Cells SplineCore SplinePotential Simple

theorem PF :
    3*V ≤ R.price+C.price+s-2+h s := by decide +kernel

theorem PP :
    4*V ≤ 2*H.price+C.price-2+h g := by decide +kernel

theorem PPopp :
    4*V ≤ 5/4+2*h (1/4)+2*h (3/8) := by decide +kernel

theorem soloF : V + 3/8 ≤ 593/1000 + h (3/8) := by decide +kernel

theorem soloP : 2*V ≤ 51/100 + 1/8 + h (1/4) + h (5/8) := by decide +kernel

theorem solo_simple (j : Simple) (f : Bool) :
    j.price+(if f then 593/1000 else 51/100) ≤ (j.deg+1)*j.target f + h (j.target f) := by
  cases j <;> cases f <;> decide +kernel

theorem transfer (j : Simple) (hj : j.degreeOne = true) :
    j.price+2*V ≤ h s+C.price+H.price-1 := by
  cases j <;> try cases hj
  all_goals decide +kernel

theorem settle_pair (j : Simple) (hj : j.degreeOne = false) :
    j.bias+s-j.bias*s ≤ j.t ∧
    j.price+2*V ≤ (j.deg+1)*j.t-1+H.price+h s+h j.t := by
  cases j <;> try cases hj
  all_goals decide +kernel

def smaller (i j : Simple) : Rat := if i = H ∨ j = H then 1/2 else s

theorem both_one (i j : Simple) (hi : i.degreeOne = true) (hj : j.degreeOne = true) :
    i.price+j.price ≤ C.price+h (smaller i j) := by
  cases i <;> cases j <;> try cases hi
  all_goals try cases hj
  all_goals decide +kernel

theorem both_C :
    C.price+C.price ≤ K.price + h (627/1000) + 627/1000 := by decide +kernel

def bigger (i j : Simple) : Rat :=
  max (if i = C then 832/1000 else 898/1000) (i.bias+j.bias-i.bias*j.bias)

theorem separate (i j : Simple) (hd : j.deg < i.deg) :
    i.bias+j.bias-i.bias*j.bias ≤ bigger i j ∧ bigger i j ≤ 1 ∧
    i.price+j.price ≤ (i.deg+1)*bigger i j+(j.deg-1)*j.bias+h (bigger i j)+h j.bias := by
  cases i <;> cases j <;> revert hd <;> decide +kernel

theorem guard_W (p : Rat) :
    Q (s+g*p) = G p + 660494916/1000000000 := by
  unfold Q G
  rw [promoted_price, show (1000*(s+g*p)-533)/467=p by unfold s g; grind]

theorem create_W (p : Rat) : G p + H.price ≤ Q (s+g*p) + h s := by
  have hs : H.price ≤ 660494916/1000000000 + h s := by decide +kernel
  rw [guard_W]; grind

theorem create_W_pair (p : Rat) : G p + 2*V ≤ Q (s+g*p) + h s + H.price - 1 := by
  have hs : 2*V+1 ≤ 2*H.price := by decide +kernel
  have := create_W p; grind

end Estimates
end Coordinated
