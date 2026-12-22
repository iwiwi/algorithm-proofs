module

public import RangeMode.MachineRules
public import RangeMode.Baseline

@[expose] public section

namespace RangeMode.Concrete
open RAM Machine Machine.Cmd Fringe

def cap (n : Nat) := 128*n

def occ (n : Nat) (m : Tape) : Positions.Access :=
  ⟨m,fun i => m (n+i),fun i => m (2*n+m (n+i)),fun i => m (3*n+i),fun j => m (4*n+j)⟩

def orderedKey (A : List Nat) (j : Nat) :=
  if j < A.length then Positions.key A (Positions.endAt A j - 1) else 0

def sample (A : List Nat) (s h : Nat) := orderedKey A (h*s)

def pre (A : List Nat) (s B h j : Nat) := (A.take (j*B)).count (sample A s h)

def stride (s L : Nat) := Unary.blocks s L

structure Prefix (A : List Nat) (s B : Nat) (m : Tape) : Prop where
  key : ∀ h, h < B → m (5*A.length+h) = sample A s h
  count : ∀ h j, h < B → j < s → m (7*A.length+h*s+j) = pre A s B h j

structure Packed (A : List Nat) (g b L : Nat) (m : Tape) : Prop where
  rank : ∀ i d, i < 2^g → d < stride (2^g) L →
    m (9*A.length+i*stride (2^g) L+d) = Unary.rank (2^g) (Interior.raw A g b i) (d*L)
  data : ∀ i d, i < 2^g → d < stride (2^g) L →
    m (17*A.length+i*stride (2^g) L+d) = Unary.chunk (2^g) (Interior.raw A g b i) L (d*L)

structure Index (A : List Nat) (g b L : Nat) (m : Tape) : Prop where
  pos : Positions.Correct A (occ A.length m)
  heavy : Prefix A (2^g) (2^b) m
  rows : Packed A g b L m

def Params (n g b L : Nat) (r : Tape) : Prop :=
  r 0 = n ∧ r 4 = L ∧ r 5 = 2^g ∧ r 6 = 2^b ∧ r 7 = stride (2^g) L

theorem Params.keep {n g b L r u k} (h : Params n g b L r) (hk : Keep k r u)
    (hl : 8 ≤ k := by decide) : Params n g b L u :=
  ⟨(hk 0 (by omega)).trans h.1,(hk 4 (by omega)).trans h.2.1,
    (hk 5 (by omega)).trans h.2.2.1,(hk 6 (by omega)).trans h.2.2.2.1,
    (hk 7 (by omega)).trans h.2.2.2.2⟩

theorem stride_fit {n g b L} (h : Linear.Scale n g b L) :
    2^g*stride (2^g) L ≤ 6*n := by
  have hq : 2^g * (2*2^g/L) ≤ 2 * 2^L := by
    apply Nat.le_of_mul_le_mul_right _ h.hl
    rw [Nat.mul_assoc]
    apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _))
    rw [Nat.mul_left_comm, Nat.mul_assoc 2 (2^L)]
    apply Nat.mul_le_mul_left
    rw [← h.product, Nat.mul_right_comm (2^b)]
    exact Nat.mul_le_mul_right _ h.left
  have hh := h.high
  have hg := h.small.1
  rw [stride,Unary.blocks,Nat.mul_succ]
  omega

theorem grid_fit {n g b L i} (h : Linear.Scale n g b L) (hi : i ≤ 2^g) : i*2^b ≤ 2*n := by
  rw [Nat.mul_comm]
  exact Nat.le_trans (Nat.mul_le_mul_left _ hi) (h.product ▸ h.high)

end RangeMode.Concrete
