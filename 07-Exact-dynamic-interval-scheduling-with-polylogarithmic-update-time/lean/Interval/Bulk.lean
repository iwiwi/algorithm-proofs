module

public import Interval.Exponent
public import Interval.Spine

@[expose] public section

/-!
A structural charge for the median recursion used to apply k consecutive
instructions. At most three source maps are clipped on a split. Each
source thereby contributes at most one extra run to the two subproblems
together. At a fork the charge is a logarithmic number of units for a
constant number of balanced tree operations.
-/
namespace Interval.Retention

def logBill (k r : Nat) := (k+r+2).log2 + 2

inductive Bulk : (instructions runs cost : Nat) → Prop
  | one (r : Nat) : Bulk 1 r 1
  | join {i j p q x y r : Nat} :
      Bulk i p x → Bulk j q y →
      4*i ≤ 3*(i+j) → 4*j ≤ 3*(i+j) → p+q ≤ r+3 →
      Bulk (i+j) r (x+y+logBill (i+j) r)

variable {k r w a : Nat}

theorem Bulk.positive (h : Bulk k r w) : 1 ≤ k := by
  induction h with
  | one => exact Nat.le_refl _
  | join _ _ _ _ _ l u => omega

theorem log_charged (pos : 1 ≤ k) (space : r+k ≤ a) :
    32*logBill k r ≤ mass a := by
  let z := k+r+2
  have u := small_log_power z.log2 2 (by decide)
  have v : 2^z.log2 ≤ z := Nat.log2_self_le (by unfold z; omega)
  have g : logBill k r * logBill k r ≤ 16*z := by
    rw [Nat.pow_two] at u
    change (z.log2+2)*(z.log2+2) ≤ _
    exact Nat.le_trans u (Nat.mul_le_mul_left 16 v)
  apply below
  rw [Nat.mul_mul_mul_comm]
  unfold z at g
  omega

/-- Reuse the packing inequality with one unit of output at every
fork. The volume r+4k-3 is enough to give the children additive
volumes even if all three sources split an existing run. -/
theorem Bulk.volume (h : Bulk k r w) (vol : r+4*k ≤ a+3) :
    ∃ u x y, Region k a u x y ∧ 1 ≤ u ∧ 32*w ≤ 32*k+x := by
  induction h generalizing a with
  | one r => exact ⟨4,0,0,.low 1 a,by decide,by omega⟩
  | @join i j p q f g r l u li lj runs il iu =>
    have xi := l.positive
    have xj := u.positive
    let b := p+4*i-3
    have enough : b ≤ a := by unfold b; omega
    have other : q+4*j ≤ a-b+3 := by unfold b; omega
    obtain ⟨v,x,y,lx,lv,wx⟩ := il (a := b) (by unfold b; omega)
    obtain ⟨z,h,t,rx,lz,wy⟩ := iu other
    have pay := log_charged (k := i+j) (r := r) (a := a) (by omega) (by omega)
    have tree := Region.high (u := 1) lx rx (by omega) lv lz li lj
    rw [Nat.add_sub_of_le enough,Nat.mul_one] at tree
    exact ⟨_,_,_,tree,by decide,by omega⟩

theorem Bulk.bound (h : Bulk k r w) :
    w ≤ 4096*k + 4*mass (k*r) := by
  obtain ⟨_,_,_,tree,_,bw⟩ := h.volume (a := r+4*k) (by omega)
  have budget := tree.packed
  have split := sum_near (4*(k*r)) (16*(k*k))
  rw [show (r+4*k)*(4*k) = 4*(k*r)+16*(k*k) by grind] at budget
  have left : 1*mass (4*(k*r)) ≤ 2*(mass (k*r)+1) :=
    scale_ratio (by omega)
  have right : mass (16*(k*k)) ≤ 1024*k :=
    mass_le (Nat.le_of_eq (by grind))
  have pos := h.positive
  omega

/-- The same work is O(k L) without the volume argument. -/
theorem Bulk.by_height (h : Bulk k r w) (cap : Nat) (limit : r+4*k ≤ cap) :
    w+((cap+2).log2+2) ≤ k*(1+((cap+2).log2+2)) := by
  induction h with
  | one r => omega
  | @join i j p q x y r l u _ _ runs il iu =>
    have := l.positive
    have := u.positive
    specialize il (by omega)
    specialize iu (by omega)
    have z : (i+j+r+2).log2 ≤ (cap+2).log2 :=
      (Nat.le_log2 (by omega)).mpr (Nat.le_trans (Nat.log2_self_le (by omega)) (by omega))
    unfold logBill
    rw [Nat.add_mul]
    omega

end Interval.Retention
