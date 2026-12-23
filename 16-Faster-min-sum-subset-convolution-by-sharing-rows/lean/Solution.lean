module

public import Convolution.Stream.Bound
public import Convolution.Reserve.Bound
public import Convolution.Header.Complete
public import Convolution.Peak.Pipeline
public import Convolution.Ultra.Joint
public import Convolution.Ultra.Sweep
public import Convolution.Trade.Bound

@[expose] public section
set_option autoImplicit false

namespace MSSC

/-- A uniform deterministic algorithm for exact signed min-sum subset convolution.
One program and one polynomial exponent work for every input. The program
receives the two flat arrays alone. The parameters n and b in this theorem
measure size and are absent from the machine input. -/
theorem min_sum_subset_convolution :
    ∃ (p : Program) (e : Nat),
    ∀ (n b : Nat) (f g : List Int), f.length = 2^n → g.length = 2^n →
      (∀ v ∈ f, Int.natAbs v < 2^b) → (∀ v ∈ g, Int.natAbs v < 2^b) →
    ∃ (h : List Int) (t : Nat),
      Convolution n f g h ∧ Time p (.pair (array f) (array g)) (array h) t ∧
      Space p (.pair (array f) (array g)) (array h) (32*t) ∧
      t + 2^n * (n+b+2)^3 ≤ (n+b+2)^e * (rate n + 1) ∧
      (∀ fuel ≥ t, execute fuel p (.pair (array f) (array g)) = some (array h)) ∧
      ∀ y t', Time p (.pair (array f) (array g)) y t' → y = array h :=
  ⟨Header.values,Header.verified⟩

/-- The sequential version keeps the same signed array specification,
spends a polynomial times 2.870244^n work, and uses only a polynomial
times 2^n peak space. -/
theorem low_space_convolution :
    ∃ (p : Schedule) (e : Nat),
    ∀ (n b : Nat) (f g : List Int), f.length = 2^n → g.length = 2^n →
      (∀ v ∈ f, Int.natAbs v < 2^b) → (∀ v ∈ g, Int.natAbs v < 2^b) →
    ∃ (h : List Int) (t s : Nat),
      Convolution n f g h ∧
      Stages p (kept n) b (n-kept n) f g h t s ∧
      t ≤ (n+b+2)^e*(streamRate n + 1) ∧ s ≤ (n+b+2)^e*2^n ∧
      (∀ fuel ≥ t, stream p fuel (kept n) b (n-kept n) f g = some h) ∧
      ∀ y t' s', Stages p (kept n) b (n-kept n) f g y t' s' → y = h :=
  ⟨.localRun algorithm,stream_correct⟩

/-- Returning the smallest minimizing index in every tie costs
the same exponential base as the values alone. The two arrays are the
entire input. -/
theorem convolution_with_witnesses :
    ∃ (p : Program) (e : Nat),
    ∀ (n b : Nat) (f g : List Int), f.length = 2^n → g.length = 2^n →
      (∀ v ∈ f, Int.natAbs v < 2^b) → (∀ v ∈ g, Int.natAbs v < 2^b) →
    ∃ (h w : List Int) (t : Nat),
      Convolution n f g h ∧ LeastWitness n f g h w ∧
      Time p (.pair (array f) (array g)) (.pair (array h) (array w)) t ∧
      Space p (.pair (array f) (array g)) (.pair (array h) (array w)) (32*t) ∧
      t + 2*2^n*(n+b+2)^3 ≤ (n+b+2)^e * (rate n + 1) ∧
      (∀ fuel ≥ t, execute fuel p (.pair (array f) (array g)) =
        some (.pair (array h) (array w))) ∧
      ∀ y t', Time p (.pair (array f) (array g)) y t' → y = .pair (array h) (array w) :=
  ⟨Header.both,Header.witnesses⟩

/-- A stronger small-space bound by running independent passes on
different collections of cuts. The per-pass program is fixed and
receives only the pass index in addition to the ordinary input. -/
theorem batched_convolution :
    ∃ (p : Schedule) (e : Nat),
    ∀ (n b : Nat) (f g : List Int), f.length = 2^n → g.length = 2^n →
      (∀ v ∈ f, Int.natAbs v < 2^b) → (∀ v ∈ g, Int.natAbs v < 2^b) →
    ∃ (h : List Int) (t s : Nat),
      Convolution n f g h ∧
      Passes p n b f g (passes n) (ceilingArray n b) h t s ∧
      t ≤ (n+b+2)^e*(passRate n + 1) ∧ s ≤ (n+b+2)^e*2^n ∧
      (∀ fuel ≥ t, repeatPass p fuel n b f g (passes n) (ceilingArray n b) = some h) ∧
      ∀ y t' s', Passes p n b f g (passes n) (ceilingArray n b) y t' s' → y = h :=
  ⟨Reserve.program,batched_correct⟩

/-- With streaming and serial reuse, the fastest time base also permits
a peak allocation base of 2.57998897, including the least witnesses.
Only the arrays are given. The allowance a pays for (pace n + 1) * a work
and 32 * a peak storage, including the scan for both size parameters. -/
theorem streamed_convolution :
    ∃ (p : Schedule) (e : Nat),
    ∀ (n b : Nat) (f g : List Int), f.length = 2^n → g.length = 2^n →
      (∀ v ∈ f, Int.natAbs v < 2^b) → (∀ v ∈ g, Int.natAbs v < 2^b) →
    ∃ (h w : List Int) (a : Nat),
      Convolution n f g h ∧ LeastWitness n f g h w ∧
      Allowance (pace n) p (.pair (array f) (array g)) (.pair (array h) (array w)) a ∧
      (pace n+1)*a + 2*2^n*(n+b+2)^3 ≤ (n+b+2)^e*(rate n+1) ∧
      32*a + 2*2^n*(n+b+2)^3 ≤ (n+b+2)^e*(peakRate n+1) ∧
      (∀ fuel ≥ (pace n+1)*a, dispatch fuel p (.pair (array f) (array g)) =
        some (.pair (array h) (array w))) ∧
      ∀ y a', Allowance (pace n) p (.pair (array f) (array g)) y a' →
        y = .pair (array h) (array w) :=
  ⟨Header.serial,Header.streamed⟩

/-- Least witnesses in the smaller space bound, with both conversion
programs included in the cost. -/
theorem batched_with_witnesses :
    ∃ (p : Program) (r : Schedule) (q : Program) (e : Nat),
    ∀ (n b : Nat) (f g : List Int), f.length = 2^n → g.length = 2^n →
      (∀ v ∈ f, Int.natAbs v < 2^b) → (∀ v ∈ g, Int.natAbs v < 2^b) →
    ∃ (h w : List Int) (t s : Nat),
      Convolution n f g h ∧ LeastWitness n f g h w ∧
      Pipeline p r q
        n b f g (.pair (array h) (array w)) t s ∧
      t ≤ (n+b+2)^e*(passRate n+1) ∧ s ≤ (n+b+2)^e*2^n ∧
      (∀ fuel ≥ t, pipeline p r q
        fuel n b f g = some (.pair (array h) (array w))) ∧
      ∀ y t' s', Pipeline p r q
        n b f g y t' s' → y = .pair (array h) (array w) :=
  ⟨Witness.Start.prepare.program,Reserve.program,Witness.Finish.recover.program,
    batched_witness_correct⟩

/-- Quadratic dependence on the precision. Both polynomial overheads
now depend only on the dimension. The schedule returns both arrays. -/
theorem quadratic_bit_convolution :
    ∃ (p : Schedule) (e : Nat),
    ∀ (n b : Nat) (f g : List Int), f.length = 2^n → g.length = 2^n →
      (∀ v ∈ f, Int.natAbs v < 2^b) → (∀ v ∈ g, Int.natAbs v < 2^b) →
    ∃ (h w : List Int) (a : Nat),
      Convolution n f g h ∧ LeastWitness n f g h w ∧
      Allowance (pace n) p (arrays n b f g) (.pair (array h) (array w)) a ∧
      (pace n+1)*a + 2*2^n*(n+b+2)^2 ≤ (n+2)^e*((b+1)^2*(rate n+1)) ∧
      32*a + 2*2^n*(n+b+2)^2 ≤ (n+2)^e*((b+1)^2*(peakRate n+1)) ∧
      (∀ fuel ≥ (pace n+1)*a, dispatch fuel p (arrays n b f g) =
        some (.pair (array h) (array w))) ∧
      ∀ y a', Allowance (pace n) p (arrays n b f g) y a' →
        y = .pair (array h) (array w) :=
  ⟨quadraticWitness,quadratic_witness_correct⟩

/-- Blockwise refinement with explicit subquadratic dependence on the
input bit bound. One schedule with work base 2.80873497 and peak base 2.57998897
returns all values and least witnesses. -/
theorem blockwise_convolution :
    ∃ (p : Schedule) (e : Nat) (r : Nat → Nat),
    (∀ b, b+1 ≤ r b ^ 3 ∧ r b ^ 3 ≤ (b+1)*32) ∧
    ∀ (n b : Nat) (f g : List Int), f.length = 2^n → g.length = 2^n →
      (∀ v ∈ f, Int.natAbs v < 2^b) → (∀ v ∈ g, Int.natAbs v < 2^b) →
    ∃ (h w : List Int) (a : Nat),
      Convolution n f g h ∧ LeastWitness n f g h w ∧
      Allowance (pace n) p (arrays n b f g) (.pair (array h) (array w)) a ∧
      (pace n+1)*a + 2*2^n*(n+b+2) ≤ (n+2)^e*((b+1)*r b*(rate n+1)) ∧
      32*a + 2*2^n*(n+b+2) ≤ (n+2)^e*((b+1)*r b*(peakRate n+1)) ∧
      (∀ fuel ≥ (pace n+1)*a, dispatch fuel p (arrays n b f g) =
        some (.pair (array h) (array w))) ∧
      ∀ y a', Allowance (pace n) p (arrays n b f g) y a' →
        y = .pair (array h) (array w) :=
  let ⟨e,h⟩ := block_witness_correct
  ⟨blockWitness,e,Chunks.arity,fun b => ⟨Chunks.below b,Chunks.above b⟩,h⟩

/-- For every fixed number j+1 of levels, reduce the precision overhead
to a (j+1)-st root factor or less. Beyond the stated threshold, the
overhead is just polynomial in n and the logarithm of the precision.
The precision after packing the least witness is n+b+1. -/
theorem digit_convolution :
    ∀ j : Nat,
    ∃ (p : Schedule) (e : Nat) (r : Nat → Nat → Nat),
    (∀ n b, 0 < r n b ∧ r n b ^ (j+1) ≤ (b+1)*(4*2^(j+1)) ∧
      (2^(n/3) ≤ b → r n b = 1)) ∧
    ∀ (n b : Nat) (f g : List Int), f.length = 2^n → g.length = 2^n →
      (∀ v ∈ f, Int.natAbs v < 2^b) → (∀ v ∈ g, Int.natAbs v < 2^b) →
    ∃ (h w : List Int) (a : Nat),
      Convolution n f g h ∧ LeastWitness n f g h w ∧
      Allowance (pace n) p (arrays n b f g) (.pair (array h) (array w)) a ∧
      (pace n+1)*a + 2*2^n*(n+b+2) ≤
        (n+bits (n+b+1)+2)^e*((n+b+1)*r n (n+b)*(rate n+1)) ∧
      32*a + 2*2^n*(n+b+2) ≤
        (n+bits (n+b+1)+2)^e*((n+b+1)*r n (n+b)*(peakRate n+1)) ∧
      (∀ fuel ≥ (pace n+1)*a, dispatch fuel p (arrays n b f g) =
        some (.pair (array h) (array w))) ∧
      ∀ y a', Allowance (pace n) p (arrays n b f g) y a' →
        y = .pair (array h) (array w) :=
  fun j =>
    let ⟨e,h⟩ := digit_witness_correct j
    ⟨digitWitness j,e,Heavy.multiplier j,Heavy.multiplier_spec j,h⟩

/-- Quasilinear precision dependence at fixed exponential bases.
The one schedule and the polynomial exponent work for all dimensions
and all signed integer widths, including b=0. -/
theorem quasilinear_convolution :
    ∃ (p : Schedule) (e : Nat),
    ∀ (n b : Nat) (f g : List Int), f.length = 2^n → g.length = 2^n →
      (∀ v ∈ f, Int.natAbs v < 2^b) → (∀ v ∈ g, Int.natAbs v < 2^b) →
    ∃ (h w : List Int) (a : Nat),
      Convolution n f g h ∧ LeastWitness n f g h w ∧
      Allowance (pace n) p (arrays n b f g) (.pair (array h) (array w)) a ∧
      (pace n+1)*a + 2*2^n*(n+b+2) ≤
        (n+bits (b+1)+2)^e*((b+1)*(280873500^n/100000000^n+1)) ∧
      32*a + 2*2^n*(n+b+2) ≤
        (n+bits (b+1)+2)^e*((b+1)*(257998900^n/100000000^n+1)) ∧
      (∀ fuel ≥ (pace n+1)*a, dispatch fuel p (arrays n b f g) =
        some (.pair (array h) (array w))) ∧
      ∀ y a', Allowance (pace n) p (arrays n b f g) y a' →
        y = .pair (array h) (array w) :=
  let ⟨e,h⟩ := linear_correct
  ⟨linearWitness,e,h⟩

/-- Linear precision dependence in the record model, with a
polynomial in n alone. The same schedule attains input-length
work and storage up to that polynomial for very wide integers. -/
theorem linear_precision_convolution :
    ∃ (p : Schedule) (e : Nat),
    ∀ (n b : Nat) (f g : List Int), f.length = 2^n → g.length = 2^n →
      (∀ v ∈ f, Int.natAbs v < 2^b) → (∀ v ∈ g, Int.natAbs v < 2^b) →
    let v := if 2^(n*n+3*n) ≤ b then 0 else pace n
    let R := if 2^(n*n+3*n) ≤ b then 2^n else 280873500^n/100000000^n + 1
    let H := if 2^(n*n+3*n) ≤ b then 2^n else 257998900^n/100000000^n + 1
    ∃ (h w : List Int) (a : Nat),
      Convolution n f g h ∧ LeastWitness n f g h w ∧
      Allowance v p (arrays n b f g) (.pair (array h) (array w)) a ∧
      (v+1)*a + 2*2^n*(n+b+2) ≤
        (n+2)^e*((b+1)*R) ∧
      32*a + 2*2^n*(n+b+2) ≤
        (n+2)^e*((b+1)*H) ∧
      (∀ fuel ≥ (v+1)*a, dispatch fuel p (arrays n b f g) =
        some (.pair (array h) (array w))) ∧
      ∀ y a', Allowance v p (arrays n b f g) y a' →
        y = .pair (array h) (array w) :=
  let ⟨e,h⟩ := precision_correct
  ⟨precisionWitness,e,h⟩

/-- The additive term in this bound depends only on n. The
program works for all precisions and receives no cost exponent. -/
theorem additive_convolution :
    ∃ (p : Program) (c e : Nat),
    ∀ (n b : Nat) (f g : List Int), f.length = 2^n → g.length = 2^n →
      (∀ v ∈ f, Int.natAbs v < 2^b) → (∀ v ∈ g, Int.natAbs v < 2^b) →
    ∃ (h w : List Int) (a : Nat),
      Convolution n f g h ∧ LeastWitness n f g h w ∧
      Time p (arrays n b f g) (.pair (array h) (array w)) a ∧
      Space p (arrays n b f g) (.pair (array h) (array w)) (32*a) ∧
      32*a + 2*2^n*(n+b+2) ≤ (n+2)^e*(2^n*(b+1)+2^(c*n)) ∧
      (∀ fuel ≥ a, execute fuel p (arrays n b f g) =
        some (.pair (array h) (array w))) ∧
      ∀ y t, Time p (arrays n b f g) y t → y = .pair (array h) (array w) :=
  let ⟨c,e,h⟩ := additive_correct
  ⟨Ultra.packed,c,e,h⟩

/-- One schedule supports every split depth and charges a linear
factor in precision. A particular choice gives time base 2.858890
and space base 2 with least witnesses. -/
theorem tradeoff_convolution :
    ∃ (p q : Program) (r : Schedule) (e : Nat),
    ∀ (m n b : Nat) (f g : List Int), m ≤ n → f.length = 2^n → g.length = 2^n →
      (∀ v ∈ f, Int.natAbs v < 2^b) → (∀ v ∈ g, Int.natAbs v < 2^b) →
    ∃ (h w : List Int) (t s : Nat),
      Convolution n f g h ∧ LeastWitness n f g h w ∧
      Tuned p r q m n b f g (.pair (array h) (array w)) t s ∧
      t ≤ (n+2)^e*((b+1)*(3^(n-m)*(280873500^m/100000000^m+1))) ∧
      s ≤ (n+2)^e*((b+1)*(2^n+(257998900^m/100000000^m+1))) ∧
      (m = 2243*n/3067 →
        t ≤ (n+2)^e*((b+1)*(285889000^n/100000000^n+1)) ∧
        s ≤ (n+2)^e*((b+1)*2^n)) ∧
      (∀ fuel ≥ t, tuned p r q fuel m n b f g = some (.pair (array h) (array w))) ∧
      ∀ y t' s', Tuned p r q m n b f g y t' s' → y = .pair (array h) (array w) :=
  ⟨Wide.prepare.program,Wide.recover.program,Trade.program,Trade.correct⟩

end MSSC
