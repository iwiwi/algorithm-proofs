module

public import RangeMode.PackedCounts

@[expose] public section

/-! Rounded comparisons with a uniform bound on false positives.
Using an upper cut also for the left value avoids any need to record
positions inside a tie. -/
namespace RangeMode.Packed
open Probe Bucket Digits

theorem cut_mono {x : Weights} {a b : Int} (xs : List Nat) (h : a ≤ b) :
    cut xs x a ≤ cut xs x b := by
  have h1 : cut xs x a ≤ xs.length := List.findIdx_le_length
  apply Nat.le_of_not_lt
  intro ht
  have hk : cut xs x b < xs.length := by omega
  have hv : b < x xs[cut xs x b] := of_decide_eq_true (List.findIdx_getElem
    (p := fun j => decide (b < x j)) (w := hk))
  have he := List.not_of_lt_findIdx (p := fun j => decide (a < x j)) ht
  simp at he
  omega

namespace Plan

def label (z : Plan) (x : Weights) (y : Int) :=
  cut (order z.G x) x y / z.e

theorem label_bound (z : Plan) (x : Weights) (y : Int) :
    z.label x y ≤ z.R := by
  have h1 : cut (order z.G x) x y ≤ (order z.G x).length := List.findIdx_le_length
  rw [order_len] at h1
  have hm : cut (order z.G x) x y / z.e ≤ z.W^6*z.e/z.e :=
    Nat.div_le_div_right (Nat.le_trans h1 (Nat.le_of_eq z.buckets))
  rwa [Nat.mul_div_cancel _ z.ep] at hm

theorem label_mono {x : Weights} {a b : Int} (z : Plan) (h : a ≤ b) :
    z.label x a ≤ z.label x b := Nat.div_le_div_right (cut_mono _ h)

theorem label_error {z : Plan} {x : Weights} {g : Nat} {y : Int}
    (hg : g < z.G) (h : z.label x (x g) ≤ z.label x y) (he : y < x g) :
    rank (order z.G x) g / z.e = z.label x y := by
  have hm : g ∈ order z.G x := by simpa [order] using hg
  have hu := (cut_spec hm (order_sorted z.G x) (x g)).mpr (Int.le_refl _)
  have hv : cut (order z.G x) x y ≤ rank (order z.G x) g := by
    apply Nat.le_of_not_lt
    intro ha
    exact Int.not_le_of_gt he ((cut_spec hm (order_sorted z.G x) y).mp ha)
  exact Nat.le_antisymm (Nat.le_trans (Nat.div_le_div_right (Nat.le_of_lt hu)) h)
    (Nat.div_le_div_right hv)

def raw (z : Plan) (P : Prefixes) (p k g : Nat) :=
  z.N+P k (g*z.W)-P p (g*z.W)

def quot (z : Plan) (P : Prefixes) (p k : Nat) : Weights := fun g =>
  ((z.raw P p k g / z.modulus : Nat) : Int)

def res (z : Plan) (P : Prefixes) (p k g : Nat) := z.raw P p k g % z.modulus

def index (z : Plan) (l r : Nat) : Nat :=
  if l+z.modulus < r then 3 else if l < r then 2 else if l < r+z.modulus then 1 else 0

theorem index_lt (z : Plan) (l r : Nat) : z.index l r < 4 := by
  unfold index
  grind

def rem (z : Plan) (P : Prefixes) (p k i : Nat) :=
  z.res P p k (z.macroOf i)+z.inc P i k+z.W-z.inc P i p

def pick (z : Plan) (P : Prefixes) (p k i j : Nat) :=
  z.index (z.rem P p k i) (z.rem P p k j)

/-- The code 0,1,2,3 denotes a signed correction of −2,−1,0,1. -/
theorem shift {a b : Int} {l r : Nat} {z : Plan} (hl : l < 2*z.modulus) (hr : r < 2*z.modulus) :
    a*(z.modulus : Int)+l < b*(z.modulus : Int)+r ↔
      a ≤ b+(z.index l r : Int)-2 := by
  have hp : 0 < (z.modulus : Int) := Int.natCast_pos.mpr z.sp
  have he : ∀ x y : Int, x ≤ y → x*(z.modulus : Int) ≤ y*(z.modulus : Int) :=
    fun _ _ h => Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt hp)
  have ha : ∀ d : Int, a ≤ b+d → a*(z.modulus : Int) ≤
      b*(z.modulus : Int)+d*(z.modulus : Int) := by
    intro d hh; rw [← Int.add_mul]; exact he _ _ hh
  have hb : ∀ d : Int, b+d ≤ a → b*(z.modulus : Int)+d*(z.modulus : Int) ≤
      a*(z.modulus : Int) := by
    intro d hh; rw [← Int.add_mul]; exact he _ _ hh
  have h1 := ha 1
  have h0 := ha 0
  have h2 := ha (-1)
  have h3 := ha (-2)
  have h4 := hb 2
  have h5 := hb 1
  have h6 := hb 0
  have h7 := hb (-1)
  unfold index
  split
  · omega
  split
  · omega
  split <;> omega

theorem rem_lt {z : Plan} {P : Prefixes} {p k i : Nat} (h : z.inc P i k ≤ z.W) :
    z.rem P p k i < 2*z.modulus := by
  have hr : z.res P p k (z.macroOf i) < z.modulus := Nat.mod_lt _ z.sp
  unfold rem; unfold modulus at *; omega

theorem rem_eq {z : Plan} {P : Prefixes} {p k i : Nat} (h : z.Counts P)
    (hp : p < z.D) (hk : k < z.D) (hu : z.inc P i p ≤ z.W) (hv : z.inc P i k ≤ z.W) :
    z.quot P p k (z.macroOf i)*(z.modulus : Int)+z.rem P p k i =
      (z.N : Int)+P k i-P p i+z.W := by
  have hg := h.bound p hp (z.start i)
  have hf := inc_eq h hp hu
  have he := inc_eq h hk hv
  have h0 := Nat.mod_add_div (z.raw P p k (z.macroOf i)) z.modulus
  rw [Nat.mul_comm z.modulus] at h0
  have h1 : z.quot P p k (z.macroOf i)*(z.modulus : Int)+z.res P p k (z.macroOf i) =
      (z.raw P p k (z.macroOf i) : Int) := by
    rw [quot,← Int.natCast_mul,res,← Int.natCast_add,Nat.add_comm]
    exact congrArg Int.ofNat h0
  have h2 : z.raw P p k (z.macroOf i) = z.N + P k (z.start i) - P p (z.start i) := rfl
  unfold rem
  omega

end Plan
end RangeMode.Packed
