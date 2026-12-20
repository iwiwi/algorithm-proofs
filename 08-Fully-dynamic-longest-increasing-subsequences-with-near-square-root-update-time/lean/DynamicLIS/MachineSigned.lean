module

public import DynamicLIS.MeasuredWindow

@[expose] public section

set_option autoImplicit false
namespace DynamicLIS.Machine
variable {K : Type} [LT K] [DecidableLT K] {W t u : Nat} {a b : Int}
  {self f g : Code} {x : Value K}

theorem Runs.addI (hf : Runs W self f x (.num a) t) (hg : Runs W self g x (.num b) u)
    (hw : (a+b).natAbs≤W) : Runs W self (.sum f g) x (.num (a+b)) (t+u+6) :=
  hf.bin hg .add hw

theorem Runs.subI (hf : Runs W self f x (.num a) t) (hg : Runs W self g x (.num b) u)
    (hw : (a-b).natAbs≤W) : Runs W self (.diff f g) x (.num (a-b)) (t+u+6) :=
  hf.bin hg .sub hw

theorem Runs.leI (hf : Runs W self f x (.num a) t) (hg : Runs W self g x (.num b) u)
    (hw : 0<W) :
    Runs W self (.le f g) x (.ofBool (decide (a≤b))) (t+u+6) :=
  hf.bin hg .le (Value.bool_word (K := K) hw _)

theorem Runs.eqI (hf : Runs W self f x (.num a) t) (hg : Runs W self g x (.num b) u)
    (hw : 0<W) :
    Runs W self (.eq f g) x (.ofBool (decide (a=b))) (t+u+6) :=
  hf.bin hg .eq (Value.bool_word (K := K) hw _)

theorem Runs.ltI (hf : Runs W self f x (.num a) t) (hg : Runs W self g x (.num b) u)
    (hw : 0<W) :
    Runs W self (.lt f g) x (.ofBool (decide (a<b))) (t+u+6) :=
  hf.bin hg .lt (Value.bool_word (K := K) hw _)

def Code.minI (f g : Code) := Code.branch (.le f g) f g
def Code.maxI (f g : Code) := Code.branch (.le f g) g f

theorem Runs.minI (hf : Runs W self f x (.num a) t) (hg : Runs W self g x (.num b) u)
    (hw : 0<W) :
    Runs W self (.minI f g) x (.num (min a b)) (t+u+8+max t u) := by
  by_cases h : a≤b
  · rw [Int.min_eq_left h]
    exact ((hf.leI hg hw).test_yes h hf).weaken (by omega)
  · rw [Int.min_eq_right (by omega)]
    exact ((hf.leI hg hw).test_no h hg).weaken (by omega)

theorem Runs.maxI (hf : Runs W self f x (.num a) t) (hg : Runs W self g x (.num b) u)
    (hw : 0<W) :
    Runs W self (.maxI f g) x (.num (max a b)) (t+u+8+max t u) := by
  by_cases h : a≤b
  · rw [Int.max_eq_right h]
    exact ((hf.leI hg hw).test_yes h hg).weaken (by omega)
  · rw [Int.max_eq_left (by omega)]
    exact ((hf.leI hg hw).test_no h hf).weaken (by omega)

theorem Runs.mulI (hf : Runs W self f x (.num a) t) (hg : Runs W self g x (.num b) u)
    (hw : (a*b).natAbs≤W) : Runs W self (.bin .mul f g) x (.num (a*b)) (t+u+6) :=
  hf.bin hg .mul hw

theorem Runs.mul {i j : Nat} (hf : Runs W self f x (.nat i) t)
    (hg : Runs W self g x (.nat j) u) (hw : i*j≤W) :
    Runs W self (.bin .mul f g) x (.nat (i*j)) (t+u+6) := by
  simp only [Value.nat,Int.natCast_mul] at hf hg ⊢
  exact hf.mulI hg (by rw [←Int.natCast_mul,Int.natAbs_natCast]; exact hw)

end DynamicLIS.Machine
