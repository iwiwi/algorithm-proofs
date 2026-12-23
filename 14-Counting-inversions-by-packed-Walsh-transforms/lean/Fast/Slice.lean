module

public import Fast.Wires

@[expose] public section
namespace Fast.Tab

structure Slice where
  h : ℕ
  ell : ℕ
  high : 4 ≤ h
  pos : 1 ≤ ell

namespace Slice
abbrev s (q : Slice) := 2^q.h
def B (q : Slice) := q.s*q.s
def M (q : Slice) := q.s*q.B
def a (q : Slice) := q.h*q.ell
def L (q : Slice) := q.s*q.a
def W (q : Slice) := q.M*q.a
def lanes (q : Slice) := q.M*q.ell
def D (q : Slice) := 128*q.W
def U (q : Slice) := 2^q.D
def d (q : Slice) := 8*q.h
def base (q : Slice) := 2^q.d
def maxG (q : Slice) := q.s*(3*q.h)
def slots (q : Slice) (g : ℕ) := q.s+1+g
def cap (q : Slice) (n : ℕ) := 2^(n*q.d)

variable (q : Slice)

theorem hp : 0 < q.h := by have := q.high; omega
theorem ep : 0 < q.ell := q.pos
theorem sp : 0 < q.s := Nat.pow_pos (by decide)
theorem hs : q.h < q.s := Nat.lt_two_pow_self
theorem big : 16 ≤ q.s := Nat.pow_le_pow_right (by decide : 0 < 2) q.high
theorem Bp : 0 < q.B := Nat.mul_pos q.sp q.sp
theorem Mp : 0 < q.M := Nat.mul_pos q.sp q.Bp
theorem ap : 0 < q.a := Nat.mul_pos q.hp q.ep
theorem Lp : 0 < q.L := Nat.mul_pos q.sp q.ap
theorem Wp : 0 < q.W := Nat.mul_pos q.Mp q.ap
theorem width : 8 ≤ q.D := by unfold D; have := q.Wp; omega
theorem dp : 0 < q.d := Nat.mul_pos (by decide) q.hp
theorem Upos : 0 < q.U := Nat.pow_pos (by decide)
theorem Bpow : q.B = 2^(2*q.h) := by rw [B,s,two_mul,pow_add]
theorem Mpow : q.M = 2^(3*q.h) := by rw [M,Bpow,s,← pow_add]; congr 1; omega
theorem Wrow : q.W = q.B*q.L := by unfold W M L; ring
theorem Wlane : q.W = q.lanes*q.h := by unfold lanes W a; ring
theorem h_le_a : q.h ≤ q.a := Nat.le_mul_of_pos_right _ q.ep
theorem a_le_L : q.a ≤ q.L := Nat.le_mul_of_pos_left _ q.sp
theorem L_le_W : q.L ≤ q.W := by rw [Wrow]; exact Nat.le_mul_of_pos_left _ q.Bp
theorem M_le_W : q.M ≤ q.W := Nat.le_mul_of_pos_right _ q.ap
theorem h_le_W : q.h ≤ q.W := q.h_le_a.trans (q.a_le_L.trans q.L_le_W)
theorem s_le_M : q.s ≤ q.M := Nat.le_mul_of_pos_right _ q.Bp
theorem s_le_W : q.s ≤ q.W := q.s_le_M.trans q.M_le_W
theorem basepow : q.base = q.s^8 := by rw [base,d,s,mul_comm 8,pow_mul]

theorem M_lt_base : q.M < q.base := by
  rw [Mpow,base,d]
  exact Nat.pow_lt_pow_right (by decide) (by have := q.hp; omega)

theorem doubleS : 2*q.s ≤ q.M := by
  rw [M,Nat.mul_comm 2]
  exact Nat.mul_le_mul_left _ (by have := q.big; unfold B; nlinarith)

theorem slots_le {g : ℕ} (hg : g ≤ q.maxG) : q.slots g ≤ q.M := by
  have e : q.s*(3*q.h)+2*q.s ≤ q.s*q.B := by
    rw [Nat.mul_comm 2,← Nat.mul_add]
    apply Nat.mul_le_mul_left
    have := q.hs
    have := q.big
    unfold B; nlinarith
  unfold slots
  unfold M maxG at *
  have := q.sp
  omega

theorem slot_bits {g : ℕ} (hg : g ≤ q.maxG) : 5*(q.slots g*q.d) < q.D := by
  have e := Nat.mul_le_mul (q.slots_le hg) q.h_le_a
  change q.slots g*q.h ≤ q.W at e
  rw [d,show 5*(q.slots g*(8*q.h))=40*(q.slots g*q.h) by ring,D]
  have := q.Wp
  omega

theorem gate_space {g : ℕ} (hg : g ≤ q.maxG) : q.slots g < q.base :=
  (q.slots_le hg).trans_lt q.M_lt_base

theorem word_lt {a : ℕ} (h : a ≤ 64*q.W) : a < q.U :=
  lt_of_le_of_lt (show a ≤ q.D by unfold D; omega) Nat.lt_two_pow_self

theorem cap_lt {a : ℕ} (h : a ≤ 64*q.W) : 2^a < q.U :=
  Nat.pow_lt_pow_right (by decide) (by unfold D; have := q.Wp; omega)

theorem base4 : q.base^4 < q.U := by
  rw [base,← pow_mul]
  apply q.cap_lt
  unfold d
  have := q.h_le_W
  omega

theorem base_lt : q.base < q.U := by
  simpa only [pow_one] using (lt_of_le_of_lt (Nat.pow_le_pow_right
    (show 0 < q.base from Nat.pow_pos (by decide)) (show 1 ≤ 4 by decide)) q.base4)

theorem gate_limit : q.maxG+1 < q.base := by
  have h := q.gate_space (le_refl q.maxG)
  unfold slots at h
  omega

theorem elt_lt {x : ℕ} (h : x ≤ q.M) : x < q.U := h.trans_lt (q.M_lt_base.trans q.base_lt)

theorem s_lt : q.s < q.U := q.elt_lt q.s_le_M

theorem small_sum {x y : ℕ} (h : x ≤ q.base) (k : y ≤ q.base) : x+y < q.U := by
  have hb := (q.big.trans q.s_le_M).trans q.M_lt_base.le
  apply lt_of_le_of_lt _ q.base4
  have he : q.base^2 ≤ q.base^4 := Nat.pow_le_pow_right (by omega) (by decide)
  exact le_trans (by nlinarith) he

theorem small_mul {x y : ℕ} (h : x ≤ q.base) (k : y ≤ q.base) : x*y < q.U := by
  have hb := (q.big.trans q.s_le_M).trans q.M_lt_base.le
  apply lt_of_le_of_lt (Nat.mul_le_mul h k)
  rw [← sq]
  exact lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 4)) q.base4

end Slice

structure Modulus extends Slice where
  p : ℕ
  hp₀ : p.Prime
  large : 2^h < p
  upper : p ≤ 2*(2^h)

namespace Modulus
instance (q : Modulus) : Fact q.p.Prime := ⟨q.hp₀⟩
variable (q : Modulus)
theorem p_lt_M : q.p ≤ q.M := q.upper.trans q.doubleS
theorem p_lt : q.p < q.U := q.elt_lt q.p_lt_M
theorem pbase : q.p < q.base := q.p_lt_M.trans_lt q.M_lt_base
theorem prime : 2 < q.p := by have := q.big; have : q.s < q.p := q.large; omega
theorem pp : 0 < q.p := q.hp₀.pos
theorem fit : q.p ≤ 2^(2*q.h) := by
  rw [← Slice.Bpow]
  apply q.upper.trans
  rw [Slice.B]
  exact Nat.mul_le_mul_right _ (by have := q.big; omega)
end Modulus
end Fast.Tab
