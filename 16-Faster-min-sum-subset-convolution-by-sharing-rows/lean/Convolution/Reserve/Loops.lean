module

public import Convolution.Stream.Semantics
public import Convolution.Semantics

@[expose] public section
set_option autoImplicit false

namespace MSSC

/-- Number of independent passes for the alternative small-space algorithm. -/
def passes (n : Nat) := 2706927^n / 2000000^n + 1

/-- The work multiplier of an independent pass is gear n plus one. -/
def gear (n : Nat) := 1053514^n / 1000000^n

def passRate (n : Nat) := 2851786^n / 1000000^n

/-- The per-pass program receives an index followed by the ordinary input. -/
def passInput (n b j : Nat) (f g : List Int) := Datum.pair (.num j) (arrays n b f g)

/-- Evaluate consecutive passes. The recursion on the count is a tail call.
Only the two inputs, counters, current answer and one workspace are live. -/
def repeatPass (p : Schedule) (fuel n b : Nat) (f g : List Int) :
    Nat → List Int → Option (List Int)
  | 0, h => some h
  | j+1, h => do
    let a ← dispatch fuel p (passInput n b j f g)
    repeatPass p fuel n b f g j (h.zipWith min (decodeList a))

/-- A loop runs from the highest index to zero. At each step the old
workspace is released, and the accumulator and result fit b+1 magnitude
bits. The local allowance covers input, copying, output, flags, counters
and componentwise comparisons. -/
inductive Passes (p : Schedule) (n b : Nat) (f g : List Int) :
    Nat → List Int → List Int → Nat → Nat → Prop
  | done {h : List Int} :
      BlockFits n (b+1) h →
      Passes p n b f g 0 h h (overhead n b) (overhead n b)
  | step {j t u v : Nat} {h a y : List Int} :
      j < passes n →
      BlockFits n b f → BlockFits n b g → BlockFits n (b+1) h → BlockFits n (b+1) a →
      Allowance (gear n) p (passInput n b j f g) (array a) t →
      Passes p n b f g j (h.zipWith min a) y u v →
      Passes p n b f g (j+1) h y (overhead n b + (gear n+1)*t + u) (max (overhead n b + 32*t) v)

/-- Initial upper bound. Two b-bit signed inputs sum to at most this. -/
def ceilingArray (n b : Nat) := List.replicate (2^n) (Int.ofNat (2^(b+1)-1))

end MSSC
