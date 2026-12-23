module

public import Convolution.Rate.Plan

@[expose] public section
set_option autoImplicit false

/-!
## Fixed proportions for a pass using linear space in the array length

A pattern prescribes a triple (a,b,a) for the prefix and (x,x,z) for
the suffix per N original positions. The remaining positions will be
fixed in each task. Quantities with subscripts P and S refer to the
prefix and suffix. All rates are certified using exact integers.
-/

namespace MSSC.Reserve

inductive Pattern where
  | central | adjacent | middle | near | upper | high | higher | last | low | rare

structure Data where
  N : Nat
  a : Nat
  b : Nat
  x : Nat
  z : Nat
  u : Nat
  q : Nat
  multiplier : Nat
  growth : Nat

def Pattern.data : Pattern → Data
  | .central => ⟨2198,261,569,163,265,521178,260770,57996816008931864937631670759546839929937988103383,3000000⟩
  | .adjacent => ⟨3344,398,863,248,402,522877,260096,5119185379708993925748974871632270731640462478293205871687976063832451354940,2999999⟩
  | .middle => ⟨3425,408,882,254,412,523834,259717,349193434033301613588087655168237313222082107814709600216314912586568329425123,2999972⟩
  | .near => ⟨3183,381,813,236,382,527936,258095,1159072878617468265071704574289610256580617646590221051534537613499127529,2999929⟩
  | .upper => ⟨2673,326,660,198,319,544673,251524,3292698764332639136679294921528334133117907762152788579469162,2999626⟩
  | .high => ⟨310,38,72,23,40,566045,243243,10435097,2997147⟩
  | .higher => ⟨82,10,16,6,14,621773,222222,71,2981772⟩
  | .last => ⟨55,7,11,3,11,627794,220000,17,2898645⟩
  | .low => ⟨153,18,45,12,11,478907,277778,2910,2944978⟩
  | .rare => ⟨55,7,14,3,6,548584,250000,17,2865700⟩

namespace Data
variable (w : Data)

def m := w.a+w.b+w.a
def k := w.x+w.x
def d := w.k+w.z
def width := w.m+w.d
def price := 1023*2^(w.N-10)
def fee := w.price*w.multiplier
def bias : Bias := ⟨0,0,0,0,0,0,0,1,1,1,w.u,w.u,500000,w.q⟩
def preNum := w.m^w.m
def preDen := w.a^w.a*w.b^w.b*w.a^w.a
def postNum := w.d^w.d
def postDen := w.x^w.x*w.x^w.x*w.z^w.z
def capNum := w.preNum*w.postNum
def capDen := w.preDen*w.postDen
def levelDen := w.k^w.k*w.z^w.z
def rightDen := w.x^w.x*(w.x+w.z)^(w.x+w.z)

/-- Largest integer giving strict slack on the dense term.
It may differ from the work-to-space ratio. -/
def saving := (w.fee*w.preDen-1)/(w.preNum*2^w.d)

def wt (v : Factors) := v.weight w.a w.b w.a

end Data

namespace Pattern
variable (p : Pattern)

theorem widths :
    let w := p.data
    10 ≤ w.N ∧ w.N ≤ 3500 ∧ w.width ≤ w.N ∧ w.N ≤ 2*w.width ∧ w.k ≤ 512 := by
  cases p <;> decide
theorem pos :
    let w := p.data
    0 < w.a ∧ 0 < w.b ∧ 0 < w.x ∧ 0 < w.z ∧
      0 < w.multiplier ∧ 0 < w.growth ∧ w.growth ≤ 3000000 := by
  cases p <;> decide

theorem left_pos :
    let v := p.data.bias.leftFactors
    0 < v.left ∧ 0 < v.right ∧ 0 < v.absent := by cases p <;> decide
theorem move_pos :
    let v := p.data.bias.moveFactors
    0 < v.left ∧ 0 < v.right ∧ 0 < v.absent := by cases p <;> decide

theorem gear_check :
    let w := p.data
    w.multiplier * 1000000^w.N ≤ 1053514^w.N := by
  cases p <;> decide +kernel

theorem room_check :
    let w := p.data
    3^w.m*2^w.k < w.price ∧ 2^w.m*2^w.d*2^w.k < w.price ∧ 3^w.d < w.price := by
  cases p <;> decide +kernel

theorem front_check :
    let w := p.data
    3^w.m * 2^w.d < w.fee ∧ 2^w.m*2^w.d*2^w.k*2^w.k < w.fee := by
  cases p <;> decide +kernel

theorem stock_check :
    let w := p.data
    2^w.k*w.preNum < w.price*w.preDen ∧
    w.preNum*w.postNum < w.price*(w.preDen*w.levelDen) ∧
    w.preNum*w.postNum < w.price*(w.preDen*w.rightDen) := by
  cases p <;> decide +kernel

theorem saving_pos : 0 < p.data.saving := by cases p <;> decide +kernel

theorem dense_check :
    let w := p.data
    2^w.d*w.saving*w.preNum < w.fee*w.preDen := by
  cases p <;> decide +kernel

theorem right_check :
    let w := p.data
    5^w.m*2^w.d*2^w.k < w.fee*w.saving*2^w.m := by
  cases p <;> decide +kernel

theorem left_check :
    let w := p.data
    let v := w.bias.leftFactors
    v.gross^w.m*w.postNum*2^w.k < w.fee*w.saving*(2^w.m*w.wt v)*w.postDen := by
  cases p <;> decide +kernel

theorem phase_check :
    let w := p.data
    let v := w.bias.moveFactors
    v.gross^w.m*w.postNum < w.fee*w.saving*(2^w.m*w.wt v)*w.postDen := by
  cases p <;> decide +kernel

theorem volume_check :
    let w := p.data
    (2*w.growth)^w.N*w.capDen < 2706927^w.N*w.capNum := by
  cases p <;> decide +kernel

theorem price_check : p.data.price*1024=1023*2^p.data.N := by cases p <;> decide +kernel

theorem price_pos : 0 < p.data.price :=
  Nat.mul_pos (by decide) (Nat.pow_pos (by decide))

theorem pre_pos : 0 < p.data.preDen :=
  Nat.mul_pos (Nat.mul_pos (Nat.pow_pos p.pos.1) (Nat.pow_pos p.pos.2.1)) (Nat.pow_pos p.pos.1)
theorem post_pos : 0 < p.data.postDen :=
  Nat.mul_pos (Nat.mul_pos (Nat.pow_pos p.pos.2.2.1) (Nat.pow_pos p.pos.2.2.1))
    (Nat.pow_pos p.pos.2.2.2.1)

end Pattern
end MSSC.Reserve
