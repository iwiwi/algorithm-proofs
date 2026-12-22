module

public import RangeMode.Linear

@[expose] public section

/-! Explicit finite inequalities for the packed linear-space index.
L is the payload width, g the log number of blocks and b the log block
width. We use only powers of two and integer division in the schedule. -/
namespace RangeMode.Linear
open Interior

def grid (L : Nat) := (L+L.log2)/2

structure Scale (n g b L : Nat) : Prop where
  hn : 0 < n
  hl : 0 < L
  split : b+g = L
  low : n < 2^L
  high : 2^L ≤ 2*n
  left : 2^g ≤ 2^b*L
  right : 2^b*L ≤ 4*2^g
  wide : L ≤ 2*2^g

theorem choose_scale {n : Nat} (hn : 0 < n) :
    let L := n.log2+1
    Scale n (grid L) (L-grid L) L := by
  let L := n.log2+1
  let g := grid L
  let b := L-g
  have hl : 0 < L := Nat.zero_lt_succ _
  have hj := Nat.log2_self_le (Nat.ne_of_gt hl)
  have hj' : L.log2 < L := Nat.lt_of_lt_of_le Nat.lt_two_pow_self hj
  have hc : g ≤ L ∧ L.log2 ≤ g ∧ g ≤ b+L.log2 ∧ b+L.log2 ≤ g+1 := by
    dsimp [b,g,grid]; omega
  have ht : L ≤ 2^(L.log2+1) := Nat.le_of_lt Nat.lt_log2_self
  change Scale n g b L
  refine ⟨hn,hl,by dsimp [b]; omega,Nat.lt_log2_self,?_,?_,?_,?_⟩
  · rw [show L = n.log2+1 from rfl,Nat.pow_succ,Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.log2_self_le (Nat.ne_of_gt hn))
  · apply Nat.le_trans (Nat.pow_le_pow_right (by decide) hc.2.2.1)
    rw [Nat.pow_add]
    exact Nat.mul_le_mul_left _ hj
  · apply Nat.le_trans (Nat.mul_le_mul_left _ ht)
    rw [← Nat.pow_add,show 4=2^2 by decide,← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · apply Nat.le_trans ht
    rw [Nat.mul_comm,Nat.pow_succ]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hc.2.1)

theorem Scale.product {n g b L : Nat} (h : Scale n g b L) : 2^b*2^g = 2^L := by
  rw [← Nat.pow_add,h.split]

theorem Scale.root {n g b L : Nat} (h : Scale n g b L) :
    (2^b)^2*L ≤ 8*n ∧ (2^g)^2 ≤ 2*n*L := by
  constructor
  · rw [Nat.pow_two,Nat.mul_assoc]
    apply Nat.le_trans (Nat.mul_le_mul_left _ h.right)
    rw [Nat.mul_left_comm,h.product]
    have hh := h.high
    omega
  · rw [Nat.pow_two]
    apply Nat.le_trans (Nat.mul_le_mul_right _ h.left)
    rw [Nat.mul_right_comm,h.product]
    exact Nat.mul_le_mul_right _ h.high

theorem power_absorb (L : Nat) {d : Nat} (hd : 0 < d) : L^d ≤ d^d * 2^L := by
  have ht : L ≤ d * 2^(L/d) := by
    have hi : L/d+1 ≤ 2^(L/d) := Nat.lt_two_pow_self
    have h1 := Nat.mul_le_mul_left d hi
    rw [Nat.mul_succ] at h1
    have h2 := Nat.div_add_mod L d
    have h3 := Nat.mod_lt L hd
    omega
  apply Nat.le_trans (Nat.pow_le_pow_left ht d)
  rw [Nat.mul_pow,← Nat.pow_mul]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self _ _))

theorem Scale.log2_bound {n g b L : Nat} (h : Scale n g b L) : L^2 ≤ 56*2^b := by
  have hp : 2^L ≤ (2^b)^2 * L := by
    rw [← h.product,Nat.pow_two,Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ h.left
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  apply Nat.le_of_mul_le_mul_right _ h.hl
  calc
    (L^2)^2*L = L^5 := by rw [← Nat.pow_mul,← Nat.pow_succ]
    _ ≤ 5^5 * 2^L := power_absorb L (by decide)
    _ ≤ 56^2 * ((2^b)^2 * L) := Nat.mul_le_mul (by decide) hp
    _ = (56*2^b)^2 * L := by rw [Nat.mul_pow,Nat.mul_assoc]

theorem Scale.space {n g b L : Nat} (h : Scale n g b L) : words n g b L ≤ 53*n := by
  have hp := h.split
  have hg : 2^g ≤ 2^L := Nat.pow_le_pow_right (by decide) (by omega)
  have hb : 2^b ≤ 2^L := Nat.pow_le_pow_right (by decide) (by omega)
  have hq : 2^g * (2*2^g/L) ≤ 2 * 2^L := by
    apply Nat.le_of_mul_le_mul_right _ h.hl
    rw [Nat.mul_assoc]
    apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _))
    rw [Nat.mul_left_comm, Nat.mul_assoc 2 (2^L)]
    apply Nat.mul_le_mul_left
    rw [← h.product, Nat.mul_right_comm (2^b)]
    exact Nat.mul_le_mul_right _ h.left
  have he := h.product
  have hn := h.hn
  have hh := h.high
  simp only [words,body,Positions.words,Unary.slots,Unary.blocks,Nat.mul_add,Nat.mul_one]
  omega

theorem Scale.cost {n g b L : Nat} (h : Scale n g b L) :
    time g b L ≤ 22000*2^b := by
  have hp := h.split
  have hl := h.hl
  have ht := Nat.mul_le_mul (show g+2 ≤ 3*L by omega) (show 48+12*L ≤ 60*L by omega)
  have he : 3*L*(60*L) = 180*L^2 := by rw [Nat.pow_two]; grind
  have hs := h.log2_bound
  have hb : 0 < 2^b := Nat.pow_pos (by decide)
  unfold time spanTime Unary.selectTime
  omega

theorem Scale.rate {n g b L : Nat} (h : Scale n g b L) :
    (time g b L)^2*L ≤ (8*22000^2)*n := by
  apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h.cost 2))
  rw [Nat.mul_pow,Nat.mul_assoc]
  apply Nat.le_trans (Nat.mul_le_mul_left _ h.root.1)
  rw [← Nat.mul_assoc,Nat.mul_comm 8]
  exact Nat.le_refl _

end RangeMode.Linear
