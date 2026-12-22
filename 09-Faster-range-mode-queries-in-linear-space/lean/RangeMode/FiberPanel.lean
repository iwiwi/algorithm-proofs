module

public import RangeMode.FiberSplit

@[expose] public section

namespace RangeMode.Fiber
open Probe Packed Thin Digits

/-- A signed modular sum on an arbitrary collection of full-width entries.
For any at most l fixed query digits, some unit term is specific to them. -/
structure Panel where
  t : Nat
  k : Nat
  l : Nat
  w : Nat
  n : Nat
  C : Matrix
  hw : 1 < w
  fiber : ∀ x < k^t, ∀ I : Bag, I.length ≤ l → (∀ i ∈ I, i < t) →
    ∃ a < n, (C x a = 1 ∨ C x a = -1) ∧ ∀ y < k^t, C y a ≠ 0 → Same k I x y

def put (m : Data) (a z : Nat) : Data := fun j => if j=a then z else m j

theorem update (m : Data) (c : VectorI) {a n : Nat} (ha : a < n) (z : Nat) :
    dot n c (fun j => put m a z j) =
      dot n c (fun j => m j) + c a*((z : Int)-m a) := by
  unfold dot
  induction n with
  | zero => omega
  | succ n ih =>
    rw [sumI,sumI]
    by_cases h : n=a
    · subst n
      rw [sumI_congr (x := fun j => c j * (put m a z j : Int)) (y := fun j => c j * (m j : Int))
        (fun j hj => by simp [put,Nat.ne_of_lt hj])]
      simp only [put,ite_true,Int.mul_sub]
      omega
    · rw [ih (by omega)]; simp only [put,h,ite_false]; omega

theorem reach_digit {w u : Nat} (hu : u < w) (x y c : Int) (hc : c = 1 ∨ c = -1) :
    ∃ z : Nat, z < w ∧ ((x+c*((z : Int)-y)) % w).toNat = u := by
  have hw : 0 < (w : Int) := by omega
  let v := y + c*((u : Int)-x)
  let z := (v % w).toNat
  have hz : (z : Int) = v % w := Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  have he : x + c*(v-y) = u := by
    unfold v; rcases hc with rfl|rfl <;> simp <;> omega
  refine ⟨z,by have := Int.emod_lt_of_pos v hw; omega,?_⟩
  rw [hz,show x+c*(v % w-y)=x-c*y+c*(v%w) by rw [Int.mul_sub]; omega]
  have hx : (x-c*y+c*(v%w))%w=(x-c*y+c*v)%w := by
    rw [Int.add_emod,Int.mul_emod,Int.emod_emod,← Int.mul_emod,← Int.add_emod]
  rw [hx,show x-c*y+c*v=(u : Int) by rw [Int.mul_sub] at he; omega,
    Int.emod_eq_of_lt (by omega) (by omega),Int.toNat_natCast]

namespace Panel

def valid (p : Panel) (m : Data) := ∀ j, m j < p.w
def q (p : Panel) := p.k^p.t
def value (p : Panel) (m : Data) (i : Nat) := dot p.n (p.C i) (fun j => m j)
def get (p : Panel) (m : Data) (i : Nat) := ((p.value m i)%p.w).toNat

end Panel

end RangeMode.Fiber
