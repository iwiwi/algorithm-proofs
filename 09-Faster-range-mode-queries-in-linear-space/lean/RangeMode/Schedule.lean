module

public import RangeMode.Bounds
public import RangeMode.Online

@[expose] public section

/-! Integral schedule. L is the log of the padded number of positions.
s controls how much space to save. H controls the ratio of that
saving to the logarithm of the query time. -/
namespace RangeMode

structure Plan where
  L : Nat
  H : Nat
  s : Nat
  pos : 0 < H

namespace Plan
open Rule Thin Shape

def b (p : Plan) := p.H * p.s
def t (p : Plan) := 5*p.b
def z (p : Plan) := 16*p.H + 3
def k (p : Plan) := 2^p.z
def m (p : Plan) := p.k - 1
def N (p : Plan) := 2^p.L
def d (p : Plan) := 2^p.b
def r (p : Plan) := 2^(p.L-(p.z+p.m)*p.t)
def c (p : Plan) := 2^(p.L-2*p.m*p.t)
def x (p : Plan) := 2^(16*p.H)

def shape (p : Plan) : Shape :=
  ⟨p.L, p.b, p.L-p.b, 2^(4*p.b), 2^(p.L-4*p.b), p.m, p.r, p.c, p.t, p.s⟩

def ThinEnough (p : Plan) : Prop := 100*p.k*p.b ≤ p.L

theorem k_pos (p : Plan) : 0 < p.k := Nat.pow_pos (by decide)
theorem d_pos (p : Plan) : 0 < p.d := Nat.pow_pos (by decide)
theorem N_pos (p : Plan) : 0 < p.N := Nat.pow_pos (by decide)

theorem m_step (p : Plan) : p.m + 1 = p.k := by
  unfold m; have h := p.k_pos; omega
theorem z_lt (p : Plan) : p.z < p.k := Nat.lt_pow_self (by decide)
theorem b_lower (p : Plan) : p.s ≤ p.b := Nat.le_mul_of_pos_left _ p.pos

theorem narrow {p : Plan} (h : p.ThinEnough) : 100*p.b ≤ p.L := by
  have hk := Nat.mul_le_mul_right p.b (Nat.le_mul_of_pos_right 100 p.k_pos)
  exact Nat.le_trans hk h

theorem rExp {p : Plan} (h : p.ThinEnough) : (p.z+p.m)*p.t ≤ p.L := by
  unfold t
  rw [← Nat.mul_assoc]
  have hz := p.z_lt
  have hm := p.m_step
  exact Nat.le_trans (Nat.mul_le_mul_right _ (by omega : (p.z+p.m)*5 ≤ 100*p.k)) h

theorem cExp {p : Plan} (h : p.ThinEnough) : 2*p.m*p.t ≤ p.L := by
  unfold t
  rw [← Nat.mul_assoc]
  have hm := p.m_step
  exact Nat.le_trans (Nat.mul_le_mul_right _ (by omega : 2*p.m*5 ≤ 100*p.k)) h

theorem rowPower (p : Plan) : rowSize p.m = 2^(p.z+p.m) := by
  rw [rowSize,p.m_step,Nat.pow_add]
  rfl

theorem colPower (p : Plan) : colSize p.m = 2^(2*p.m) := by
  rw [colSize,Nat.pow_mul]

theorem rowFull {p : Plan} (h : p.ThinEnough) : rows p.m p.r p.t = p.N := by
  rw [rows, rowPower, ← Nat.pow_mul, r, ← Nat.pow_add, Nat.sub_add_cancel (rExp h)]; rfl

theorem colFull {p : Plan} (h : p.ThinEnough) : cols p.m p.c p.t = p.N := by
  rw [cols, colPower, ← Nat.pow_mul, c, ← Nat.pow_add, Nat.sub_add_cancel (cExp h)]; rfl

theorem widthFull {p : Plan} (h : p.ThinEnough) : p.d^4 * p.shape.W = p.N := by
  have hn := narrow h
  change (2^p.b)^4 * 2^(p.L-4*p.b) = 2^p.L
  rw [← Nat.pow_mul, ← Nat.pow_add, Nat.mul_comm p.b, Nat.add_sub_of_le (by omega)]

theorem capFull {p : Plan} (h : p.ThinEnough) : p.d * p.shape.cap = p.N := by
  have hn := narrow h
  change 2^p.b * 2^(p.L-p.b) = 2^p.L
  rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]

theorem fits {p : Plan} {n : Nat} (h : p.ThinEnough) (hn : n < p.N) :
    p.shape.Fits n := by
  have ht := narrow h
  refine ⟨hn, ?_, Nat.pow_pos (by decide), Nat.pow_pos (by decide), ?_, ?_, ?_, ?_⟩
  · change n < p.d * p.shape.cap
    rwa [capFull h]
  · change p.N ≤ 2^(4*p.b) * 2^(p.L-4*p.b)
    rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]; exact Nat.le_refl _
  · change 2^p.b * 2^(4*p.b) = 2^(5*p.b)
    rw [← Nat.pow_add, show p.b+4*p.b = 5*p.b by omega]
  · exact Nat.le_of_eq (rowFull h).symm
  · exact Nat.le_of_eq (colFull h).symm

theorem privatePower (p : Plan) : privateCount p.m = 2^(p.z+3*p.m) := by
  rw [privateCount, rowPower, colPower, ← Nat.pow_add]
  congr 1; omega

theorem commonPower (p : Plan) : common p.m = 2^(3*p.k) := by
  rw [common,p.m_step,show 4 = (2:Nat)^2 by decide, ← Nat.pow_mul, ← Nat.pow_add]
  congr 1; omega

theorem ratio (p : Plan) : common p.m * p.x = privateCount p.m := by
  rw [commonPower, privatePower, x, ← Nat.pow_add]
  have hm := p.m_step
  unfold z
  congr 1; omega

theorem scalePower (p : Plan) : p.x^p.s = p.d^16 := by
  rw [x, d, ← Nat.pow_mul, ← Nat.pow_mul, b, Nat.mul_assoc, Nat.mul_comm 16]

theorem dimPower (p : Plan) : 2^p.t = p.d^5 := by
  rw [t,d,← Nat.pow_mul,Nat.mul_comm]

theorem nodePower (p : Plan) : (privateCount p.m + common p.m)^p.t ≤ p.d^(20*p.k) := by
  have hm := p.m_step
  have hz := p.z_lt
  have hh : privateCount p.m + common p.m ≤ 2^(4*p.k) := by
    rw [privatePower,commonPower]
    apply Nat.le_trans (Nat.add_le_add
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : p.z+3*p.m ≤ 4*p.k-1))
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 3*p.k ≤ 4*p.k-1)))
    rw [← Nat.mul_two, ← Nat.pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  apply Nat.le_trans (Nat.pow_le_pow_left hh _)
  rw [d, ← Nat.pow_mul, ← Nat.pow_mul, t]
  exact Nat.le_of_eq (congrArg (fun a => 2^a) (by grind))

theorem leaves_upper (p : Plan) : leaves p.t p.s ≤ (120*p.H)^p.s := by
  have h := p.pos
  have hb := leaves_blocks (q := 60*p.H) (n := 5*p.H) (by omega) (by omega) p.s
  rwa [Nat.mul_assoc 5, ← Nat.mul_assoc 2, show 2*60 = 120 by decide] at hb

theorem leaves_saving {p : Plan} {u : Nat} (hu : (120*p.H)^u ≤ 2^p.H) :
    (leaves p.t p.s)^u ≤ p.d := by
  apply Nat.le_trans (Nat.pow_le_pow_left p.leaves_upper _)
  rw [← Nat.pow_mul, Nat.mul_comm p.s, Nat.pow_mul, d, b, Nat.pow_mul]
  exact Nat.pow_le_pow_left hu _

end Plan
end RangeMode
