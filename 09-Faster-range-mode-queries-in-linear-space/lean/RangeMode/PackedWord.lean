module

public import RangeMode.PackedOverflow

@[expose] public section

/-! A fixed radix per lane. Both levels of packing use powers of two,
so one dynamic lane is extracted by a shift and a mask. -/
namespace RangeMode.Packed
open Thin

def encode (b : Nat) : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n+1, f => b * encode b n (fun i => f (i+1)) + f 0

def lane (b x i : Nat) := x / b^i % b

theorem encode_lt {b n : Nat} {f : Nat → Nat} (h : ∀ i < n, f i < b) :
    encode b n f < b^n := by
  induction n generalizing f with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    have h0 := h 0 (by omega)
    have hp := ih (f := fun i => f (i+1)) (fun i hi => h _ (by omega))
    have hh := Nat.mul_le_mul_left b hp
    rw [Nat.mul_succ] at hh
    rw [encode,Nat.pow_succ']
    omega

theorem read_lane {b n : Nat} {f : Nat → Nat} (h : ∀ i < n, f i < b) {i : Nat} (hi : i < n) :
    lane b (encode b n f) i = f i := by
  induction n generalizing f i with
  | zero => omega
  | succ n ih =>
    have h0 := h 0 (by omega)
    have hp : 0 < b := by omega
    cases i with
    | zero =>
      rw [lane,encode,Nat.pow_zero,Nat.div_one,Nat.add_comm,Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt h0]
    | succ i =>
      rw [lane,encode,Nat.pow_succ',← Nat.div_div_eq_div_mul,Nat.add_comm,
        Nat.add_mul_div_left _ _ hp,Nat.div_eq_of_lt h0,Nat.zero_add]
      exact ih (f := fun i => f (i+1)) (fun i hi => h _ (by omega)) (by omega : i < n)

theorem encode_eq {n b : Nat} {f g : Nat → Nat} (he : ∀ i < n, f i = g i) :
    encode b n f = encode b n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    have hh := ih (f := fun i => f (i+1)) (g := fun i => g (i+1))
      (fun i hi => he _ (by omega))
    rw [encode,encode,hh,he 0 (by omega)]

namespace Plan

def radix (z : Plan) := 2^(8*z.H)
def packet (z : Plan) := z.radix^z.t
def word (z : Plan) (f : Nat → Nat) := encode z.radix z.t f
def unpack (z : Plan) (x i : Nat) := lane z.radix x i

theorem small_radix (z : Plan) : z.W^8 < z.radix := by
  rw [radix,Nat.mul_comm 8,Nat.pow_mul]
  exact Nat.pow_lt_pow_left z.small (by decide)

theorem wide (z : Plan) : z.W+1 < z.radix ∧ z.modulus < z.radix ∧
    z.R < z.radix ∧ z.W^4+1 < z.radix := by
  have ht := z.tw
  have hp := z.tp
  have hh := z.small_radix
  have hu := Nat.pow_le_pow_right z.wp (by decide : 6 ≤ 8)
  have hw := Nat.pow_lt_pow_right (show 1 < z.W by omega) (by decide : 4 < 8)
  have hm : 4*z.W ≤ z.W^8 := by
    rw [Nat.pow_succ z.W 7]
    exact Nat.mul_le_mul_right _ (Nat.le_trans (by omega) (Nat.le_self_pow (by decide) z.W))
  unfold modulus R
  omega

theorem packet_size (z : Plan) : z.packet = 2^(8*z.W) := by
  rw [packet,radix,← Nat.pow_mul,z.lanes,Nat.mul_assoc,Nat.mul_comm z.H]

theorem fits_word (z : Plan) : z.packet^14 ≤ z.F := by
  have he := z.head
  rw [z.packet_size,← Nat.pow_mul,z.f_pow]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem packet_pos (z : Plan) : 0 < z.packet := Nat.pow_pos (Nat.pow_pos (by decide))
theorem radix_le (z : Plan) : z.radix ≤ z.packet := Nat.le_self_pow (Nat.ne_of_gt z.tpos) _

theorem word_fit {z : Plan} {f : Nat → Nat} (h : ∀ i < z.t, f i < z.radix) :
    z.word f < z.packet := encode_lt h

theorem unpack_word {z : Plan} {f : Nat → Nat} (h : ∀ i < z.t, f i < z.radix)
    {i : Nat} (hi : i < z.t) : z.unpack (z.word f) i = f i := read_lane h hi

end Plan
end RangeMode.Packed
