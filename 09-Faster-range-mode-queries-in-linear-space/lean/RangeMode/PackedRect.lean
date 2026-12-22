module

public import RangeMode.PackedGain

@[expose] public section

/-! The same index with a larger frequency cap than the number
of heavy coordinates. -/
namespace RangeMode.Packed

def Plan.narrow (z : Plan) (b : Nat) (hr : 2*z.a+1 ≤ 2^b) (hb : 2^b ≤ z.C) : Plan :=
  { z with
    B := 2^b
    b := b
    D := 2^b*z.t
    b_pow := rfl
    d_eq := rfl
    room := hr
    bc := hb }

namespace Rect

def L (n : Nat) := n.log2+1
def w (n : Nat) := (L n).log2-12
def h (n : Nat) := (w n).log2+1
def v (n : Nat) := w n-h n
def a (n b : Nat) := L n - (b+v n)

structure Legal (n b : Nat) : Prop where
  large : 2^21 ≤ L n
  room : 2*L n+1 ≤ 2^b
  cap : 2*(b+v n) ≤ L n

theorem labels {n b : Nat} (p : Legal n b) :
    1024*2^(w n) ≤ a n b ∧ h n + 2 ≤ w n ∧ w n < 2^(h n) ∧
      L n ≤ 8192*2^(w n) ∧ 2^(h n) ≤ 2*((L n).log2+1) := by
  have hp : L n ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_succ _)
  have hl : 21 ≤ (L n).log2 := (Nat.le_log2 hp).mpr p.large
  have hw : 9 ≤ w n := by unfold w; omega
  have hc := p.cap
  have he : 4096*2^(w n) = 2^(L n).log2 := by
    rw [show 4096=2^12 by decide,← Nat.pow_add,show 12+w n = (L n).log2 by unfold w; omega]
  have ha := Nat.log2_self_le hp
  have hb : L n ≤ 2^((L n).log2+1) := Nat.le_of_lt Nat.lt_log2_self
  rw [Nat.pow_succ] at hb
  refine ⟨by unfold a; omega,?_,Nat.lt_log2_self,by omega,?_⟩
  · have hy : w n < 2^(w n-2) := by
      have hx := Nat.mul_le_mul_right (w n-2) (show 3 ≤ w n-2 by omega)
      exact Nat.lt_of_lt_of_le (by omega) (square_exponential (w n-2) (by omega))
    have hu := (Nat.log2_lt (by omega : w n ≠ 0)).mpr hy
    unfold h; omega
  · rw [h,Nat.pow_succ,Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.le_trans (Nat.log2_self_le (by omega : w n ≠ 0))
      (by unfold w; omega))

def layout (n b : Nat) (p : Legal n b) : Plan :=
  let z := powers (a n b) (w n) (h n) (labels p).1 (labels p).2.1 (labels p).2.2.1
  z.narrow b (by
    change 2*a n b+1 ≤ _
    have hh := p.room
    unfold a; omega) (by
    change 2^b ≤ 2^(a n b-v n)
    have hc := p.cap
    exact Nat.pow_le_pow_right (by decide) (by unfold a; omega))

structure Shape (n b : Nat) (z : Plan) : Prop where
  hn : 0 < n
  grid : z.Q*z.B = 2^(L n)
  align : z.B = 2^b
  upper : z.a ≤ L n
  wide : L n ≤ 8192*z.W
  thin : z.H ≤ 2*((L n).log2+1)

theorem choose {n b : Nat} (p : Legal n b) : Shape n b (layout n b p) := by
  have hn : 0 < n := by
    have hx := p.large
    cases n with
    | zero => contradiction
    | succ => omega
  refine ⟨hn,?_,rfl,?_,(labels p).2.2.2.1,(labels p).2.2.2.2⟩
  · change 2^(a n b+v n)*2^b = _
    have hc := p.cap
    rw [← Nat.pow_add]; congr 1; unfold a; omega
  · exact Nat.sub_le _ _

end Rect
end RangeMode.Packed
