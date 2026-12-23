module

public import Convolution.Bitmasks

@[expose] public section
set_option autoImplicit false

namespace MSSC

/-! A second algorithm splits off leading coordinates and reuses space
between three recursive calls. The fixed schedule p runs at the leaves.
A leaf is charged its full work and peak allowance. Each internal
node keeps the three flat results, releases each child's scratch space
before the next call, and returns the zero half followed by the pointwise
minimum for the one half in increasing index order. -/

/-- The number of coordinates left to the main program. -/
def kept (n : Nat) := 149*n / 222

def streamRate (n : Nat) := 2870244^n / 1000000^n

/-- Project a flat machine array to its integer entries. The leaf
rules require precisely the matching signed array before projection. -/
def decodeList (x : Datum) : List Int := x.items.map Datum.integer

/-- Split the most significant bit. The outer recursion has exact
depth d. Fuel bounds the depth of the program at each leaf. -/
def stream (p : Schedule) (fuel m b : Nat) : Nat → List Int → List Int → Option (List Int)
  | 0, f, g => (dispatch fuel p (arrays m b f g)).map decodeList
  | d+1, f, g => do
    let r := 2^(m+d)
    let u ← stream p fuel m b d (f.take r) (g.take r)
    let v ← stream p fuel m b d (f.drop r) (g.take r)
    let w ← stream p fuel m b d (f.take r) (g.drop r)
    return u ++ v.zipWith min w

/-- Dimensions and magnitudes of a flat array at a block boundary. -/
def BlockFits (n b : Nat) (l : List Int) : Prop :=
  l.length = 2^n ∧ ∀ v ∈ l, Int.natAbs v < 2^b

/-- Work and space allowance at a node, exclusive of the calls.
It covers control, splitting, flat copies, output decoding, comparisons
and the storage of all the returned flat arrays. An output uses at most
one extra magnitude bit. -/
def scanCost (n b : Nat) := 128 * 2^n * (n+2)^2 * (b+1)

/-- A looser polynomial allowance used between complete passes. -/
def overhead (n b : Nat) := 128 * 2^n * (n+b+2)^3

/-- The final two arguments bound work and peak space. A parent pays
the sum of child times and the maximum of child workspaces. -/
inductive Stages (p : Schedule) (m b : Nat) :
    Nat → List Int → List Int → List Int → Nat → Nat → Prop
  | leaf {f g h : List Int} {v a : Nat} :
      BlockFits m b f → BlockFits m b g → BlockFits m (b+1) h →
      Allowance v p (arrays m b f g) (array h) a →
      Stages p m b 0 f g h (scanCost m b + (v+1)*a) (scanCost m b + 32*a)
  | split {d t₀ t₁ t₂ s₀ s₁ s₂ : Nat} {f₀ f₁ g₀ g₁ u v w : List Int} :
      Stages p m b d f₀ g₀ u t₀ s₀ →
      Stages p m b d f₁ g₀ v t₁ s₁ →
      Stages p m b d f₀ g₁ w t₂ s₂ →
      Stages p m b (d+1) (f₀++f₁) (g₀++g₁) (u ++ v.zipWith min w)
        (scanCost (m+d+1) b + (t₀+t₁+t₂))
        (scanCost (m+d+1) b + max s₀ (max s₁ s₂))

end MSSC
