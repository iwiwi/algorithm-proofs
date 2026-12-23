# Verifying faster min-sum subset convolution

The [proved declarations](Solution.lean) and the [independent specification](Challenge.lean) state the same thirteen theorems. The simultaneous bounds in Theorem 1.1 are in `MSSC.streamed_convolution`. The proof uses the Lean 4.37.0 distribution with the [empty package manifest](lake-manifest.json). No Mathlib checkout, remote data, numerical optimizer or generated proof input is needed.

[Paper](../paper/main.pdf) · [TeX](../paper/main.tex) · [Project overview](../README.md) · [Comparator configuration](comparator.json) · [Metadata](formalization.yaml)

## Claim and scope

One finite deterministic program and one natural exponent $e$ work for every dimension $n$, bit bound $b$ and pair of explicit integer arrays of length $2^n$ with $|f(T)|,|g(T)|<2^b$. Array indices are ordinary integer masks in increasing order, starting at zero. The first coordinate of the equivalent membership vector is its most significant bit. The inputs may have ties, zero bits or an empty ground set.

The first, third and fifth statements give the program only the two input lists. The [initial pass](Convolution/Header/Prepare.lean) recovers $n$ from the first length. A [signed scan](Convolution/Header/Scan.lean) finds the largest absolute value $m$. The [bit count](Convolution/Header/Sizes.lean) is zero for $m=0$ and otherwise $1+\lfloor\log_2 m\rfloor$. It is at most every valid bound $b$. The scan and header cost at most $512(n+b+2)(2^n+1)$ work units. The [complete programs](Convolution/Header/Complete.lean) include that cost and allocation. Other statements use $n$ and $b$ as supplied size parameters.

For each $S$ the result is attained by a disjoint union $U\mathbin{\dot\cup} V=S$ and is at most $f(U)+g(V)$ for every such union. The program produces all of these integers as a flat list. It satisfies

$$t+2^n(n+b+2)^3\ \le\ (n+b+2)^e\left(\left\lfloor(280873497/100000000)^n\right\rfloor+1\right)$$

for its work budget $t$, with cumulative allocation budget $32t$. All successful time derivations agree, and the evaluator with any fuel at least $t$ returns this output. The exponent and program are quantified before the instance. The statement includes no advice, oracle, probability or restriction to sufficiently large $n$.

The formal machine in [Challenge](Challenge.lean) operates on immutable records. The work meter sums the actual branches, iterations and recursive calls. The space meter charges control, fresh records and bits of new integers. Addition, subtraction, comparison, minimum and maximum pay the combined bit length. Multiplication, Euclidean quotient and remainder pay the product of their operand lengths. Binary shifts pay for the input and the full shift distance. Trie key traversals pay for their lengths, and signed accumulation includes the largest possible intermediate sum. A program has no function-valued runtime data. The additional sequential I/O allowance is explicit. Section 10 of the paper explains the further polynomial overhead for physical addresses and scratch space. The formal theorem is about the two defined meters.

The compared statement uses plain lists. It tests submask inclusion by `T &&& S = T` with `T ≤ S` and indexes the other argument at `S - T`. The bounds ensure that all list accesses are valid. [Indices](Convolution/Indices.lean) proves the correspondence with disjoint cuts and [Bitmasks](Convolution/Bitmasks.lean) gives the list specification and its proof.

The internal mathematical tables have default zero at invalid keys. [`Input.covers`](Convolution/Arrays.lean) proves that every correctly sized pair of bounded lists occurs as an input. The typed construction computes [`Input.solve`](Convolution/Refine.lean), including prefix refinement of signed integers. Each [work derivation](Convolution/Machine.lean) contains the first-order program it certifies. The proof of the existential theorem uses `MSSC.Header.values` and `MSSC.Header.verified`. They combine the initial pass with [`MSSC.algorithm` and `MSSC.algorithm_correct`](Convolution/Main.lean). The [direct branch](Convolution/Direct.lean) scans every cut when $n\le16$. Both that procedure and the main construction are proved in every dimension. The search constants make the main branch impractical.

The second theorem, `MSSC.low_space_convolution`, uses `stream` with the schedule `.localRun algorithm` at the leaves. It proves worst-case work $O^*(2.870244^n)$ and peak space $O^*(2^n)$. The relation [Stages](Convolution/Stream/Semantics.lean) charges work for all three sequential calls, the storage of one active child and the parent’s split and merge operations, local data and flat copies. Its budget includes I/O. [Bound](Convolution/Stream/Bound.lean) connects the evaluator to this relation. The proof keeps $\lfloor 149n/222\rfloor$ low bits. All intermediate dimensions and bit bounds are proved.

The third theorem, `MSSC.convolution_with_witnesses`, uses `Header.both`, which finds the sizes and calls [witnessAlgorithm](Convolution/Witness/Program.lean). It returns a pair of arrays of signed integers. At every $S$, the first contains the minimum and the second the smallest numeric index of a submask realizing it. The algorithm packs the index into $n$ low bits and calls the main program once with bit bound $n+b$. Two sequential passes recover the quotients and nonnegative remainders, including for negative packed sums. The cost of preparing the arrays and producing the answers is charged on the same machine, with the same exponential base of 2.80873497 and a doubled I/O allowance.

The fourth theorem, `MSSC.batched_convolution`, proves worst-case work $O^*(2.851786^n)$ and peak space $O^*(2^n)$. The [pass program](Convolution/Reserve/Pass.lean) reads the original input and one pass index. It processes a share of the cuts for each profile, with thresholds computed using that pass’s hits. [Intervals](Convolution/Reserve/Intervals.lean) proves that the results cannot undershoot the true minimum and that one pass attains it. [Passes](Convolution/Reserve/Loops.lean) adds work and takes peak allocation over consecutive passes, charging for loop control, copying and merging. [Bound](Convolution/Reserve/Bound.lean) proves these bounds for `repeatPass` with the fixed number of passes $\lfloor(2706927/2000000)^n\rfloor+1$.

Inside a pass the parameter is $v=\lfloor(1053514/1000000)^n\rfloor$. An allowance $a$ pays for $(v+1)a$ work and $32a$ peak allocation. The [schedule and its evaluator](Convolution/Semantics.lean) add allowances except when using `gather` or serial reuse. The `gather` instruction consumes a producer, which can run a local program, prepare a shared table or iterate over a list. Its `Traffic` judgment pays for producing every batch. Consecutive children add work and reuse temporary storage. The dictionary charges a quadratic bit cost for every insertion. [Storage](Convolution/Flow/Storage.lean) proves a bound on the live trie for any sublist of the stream. For grouping this pays for every item. For signed accumulation it suffices to bound the number of distinct keys and the widths of the partial sums.

Each leader sends just its requested coefficients to the dictionary. For each nonzero address the program builds a table of right entries after filtering by both right ranks. Each left entry sends the records of one matching bucket. The number of reports can exceed the size of the dictionary. Their work is paid in full even if the same key occurs in every record.

The fifth theorem, `MSSC.streamed_convolution`, returns all values and least witnesses in $O^*(2.80873497^n)$ work and $O^*(2.57998897^n)$ peak space. After finding the sizes, `Header.serial` calls the [serial schedule](Convolution/Peak/Witness.lean). It uses the [value algorithm](Convolution/Peak/Main.lean) between packing and unpacking. It selects leaders from rows of the correct right rank. The [count of readings](Convolution/Flow/Restricted.lean) allows for every address giving a requested row, even when some translations coincide. The [serial rule](Convolution/Peak/Serial.lean) lets different splits reuse temporary storage, charging the full width of each retained result. [Budget](Convolution/Peak/Budget.lean) and [Copies](Convolution/Peak/Copies.lean) account for both prime searches, recomputation, the number of chart calls and their returned tables. The final work multiplier is `pace n + 1`, where `pace n` is the integer quotient of the floored work and space rates.

The sixth theorem, `MSSC.batched_with_witnesses`, proves the same output guarantees in $O^*(2.851786^n)$ work and $O^*(2^n)$ peak space. [Pipeline](Convolution/Peak/Pipeline.lean) charges the two ordinary conversion programs and the independent passes on the packed integers. The statements include the evaluator and uniqueness guarantees.

The seventh theorem, `MSSC.quadratic_bit_convolution`, limits the precision cost at the faster time bound. For an absolute $e$ the work and peak meters are at most $(n+2)^e(b+1)^2$ times $\lfloor2.80873497^n\rfloor+1$ and $\lfloor2.57998897^n\rfloor+1$ respectively. The [witness schedule](Convolution/Wide/Witness.lean) includes the two full conversions. [Filter](Convolution/Wide/Filter.lean) proves that selecting primes by global counts with multiplicities removes every false match. [Search](Convolution/Wide/Search.lean) and [Refine](Convolution/Wide/Refine.lean) meter every trial and iteration with the polynomial depending on $n$ alone. [Groups](Convolution/Wide/Groups.lean) and [Schedule](Convolution/Wide/Schedule.lean) cover direct enumeration with long operands, accounting for the time and peak of all groups. Section 13 of the paper gives the proof. The further cost of a bit-level implementation is polynomial in $n+\log(b+2)+2$ per charged unit.

The eighth theorem, `MSSC.blockwise_convolution`, sharpens this dependence to $(b+1)^{4/3}$ with the same exponential bases and a polynomial in $n$ alone. It includes one function $r$ with $b+1\le r(b)^3\le32(b+1)$ and charges $(b+1)r(b)$ in both bounds. [Individual](Convolution/Chunks/Individual.lean) shows each split is protected. [Gaps](Convolution/Chunks/Gaps.lean) and [Refresh](Convolution/Chunks/Refresh.lean) prove the invariant for three offsets. [Levels](Convolution/Chunks/Levels.lean) implements the nested loops, [Large](Convolution/Chunks/Large.lean) covers adaptive enumeration, and [Witness](Convolution/Chunks/Witness.lean) gives the joint schedule. Section 14 proves the result.

The ninth theorem, `MSSC.digit_convolution`, works at each fixed depth $J=j+1$. After packing, set $K=n+b+1$. Work and peak space have the same bases as in Theorem 1.1 and a factor $K r(n,K-1)$ times a polynomial in $n+\log(K+1)+2$. Here $r$ is positive, $r(n,K-1)^J\le 4\cdot2^J K$ and $r(n,K-1)=1$ for $K>2^{\lfloor n/3\rfloor}$. This exact integer statement implies the second part of Theorem 1.5 by taking $1/J<\epsilon$ and absorbing the logarithms. Section 15 gives the proof.

[Short](Convolution/Digits/Short.lean) uses the nested block program. For longer inputs [Join](Convolution/Heavy/Join.lean) proves composition for one-bit gaps. [Anchor](Convolution/Heavy/Anchor.lean), [Lock](Convolution/Heavy/Lock.lean) and [Step](Convolution/Heavy/Step.lean) implement the voting, exact residue tests and computation of each minimum. [Amortize](Convolution/Digits/Amortize.lean) sums the whole worst-case allowance by charging the rows at every digit and each permanent loss once. [Big](Convolution/Digits/Big.lean) includes both directions of conversion. [Witness](Convolution/Digits/Witness.lean) returns the flat lists.

The tenth theorem, `MSSC.quasilinear_convolution`, proves the first part of Theorem 1.5 with one fixed choice $J=33554432$. [Slack](Convolution/Digits/Slack.lean) checks the strict inequalities and absorbs the root factor into slightly larger bases. [Linear](Convolution/Digits/Linear.lean) gives the schedule with the common factor $(b+1)(n+\operatorname{bits}(b+1)+2)^e$ at bases $2.808735$ and $2.579989$. The exponent $e$ and program are independent of the input.

The eleventh theorem, `MSSC.linear_precision_convolution`, proves Theorem 1.6 with one fixed [schedule](Convolution/Ultra/Joint.lean) and one polynomial in $n$ alone multiplying $b+1$. The two bases are $2.808735$ and $2.579989$. If $b\ge2^{n^2+3n}$, both are $2$. This is linear in the precision for the formal meters. Physical address bits can add a polynomial in $n+\log(b+2)$.

For this last regime [Test](Convolution/Ultra/Test.lean) reduces close differences to predictions modulo three. [Packing](Convolution/Pivot/Packing.lean), [Halve](Convolution/Pivot/Halve.lean) and [Select](Convolution/Pivot/Select.lean) show why at most $2\cdot2^n+2$ original equations suffice. [Program](Convolution/Pivot/Program.lean) and [Budget](Convolution/Pivot/Budget.lean) charge the selection procedure. [Stable](Convolution/Pivot/Stable.lean) justifies carrying a fixed point by reference through the remaining rounds. [Step](Convolution/Ultra/Step.lean) pays for the exact checks and the fallback scan, [Charge](Convolution/Ultra/Charge.lean) accounts for every failure and [Sequence](Convolution/Ultra/Sequence.lean) sums over all digits. The [shared conversion tree](Convolution/Digits/Tree.lean) allows arbitrary widths. [Signed](Convolution/Ultra/Signed.lean) and [Witness](Convolution/Ultra/Witness.lean) connect the programs to the flat inputs and outputs.

The twelfth theorem, `MSSC.additive_convolution`, uses `Ultra.packed` on every input. Theorem 1.7 bounds work and cumulative allocation by $(n+2)^e(2^n(b+1)+2^{cn})$ for fixed $e,c$. [Credit](Convolution/Ultra/Credit.lean) proves that three fixed programs have a common polynomial bound in $4^n$. [Meter](Convolution/Ultra/Meter.lean) and [Additive](Convolution/Ultra/Additive.lean) absorb this bound and the digit padding. [Sweep](Convolution/Ultra/Sweep.lean) includes signed inputs, least witnesses and I/O. The parameter `Ticket.z` and the exponents are proof data. The program receives only the usual input. At $b\ge 2^{cn}$ the bound is linear in the length of fixed-width tables up to a polynomial in $n$.

The thirteenth theorem, `MSSC.tradeoff_convolution`, proves Theorem 1.8. The [evaluator](Convolution/Trade/Pipeline.lean) packs global witnesses before the recursion and decodes them at the end. At each leaf it pays the full work and peak allowance of `precisionWitness`, including its local indices. The [proof](Convolution/Trade/Bound.lean) charges $3^{n-m}(2.808735^m)$ work and $2^n+2.579989^m$ peak space with the same factor $(n+2)^{O(1)}(b+1)$ for every $0\le m\le n$. The [integer inequalities](Convolution/Trade/Powers.lean) certify the split $m=\lfloor2243n/3067\rfloor$, giving bases $2.858890$ and $2$.

## Recheck

Run these commands from the directory containing this guide. Use the pinned Lean distribution with its checker binaries and Python 3.11 or later. Two Lean threads suffice.

```sh
export LEAN_NUM_THREADS=2 RAYON_NUM_THREADS=2
bash verify.sh --fresh
```

[`verify.sh`](verify.sh) scans the source tree with the [checker](../verification/check.py), reads each header with `lean --deps-json`, checks the local import graph and builds a clean copy under `.lake`. It prints the exact statements and checks all reports from [Audit.lean](Audit.lean). The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. Each independent Challenge theorem has one intentional proof placeholder for comparison. Solution and its imports have none.

The default `bash verify.sh` stops after the dependency audit. The `--fresh` mode also executes [Examples.lean](Examples.lean), performs fresh kernel replay, exports the thirteen declarations from each module separately and runs `con-ron --verified --jobs=2 --compare`. To include the standard and paranoid Lean kernels, lean4lean, Nanoda, con-ron and con-leche via Comparator, run

```sh
bash verify.sh --full
```

That mode gives Comparator its own fresh source copy before it builds either module and uses the Comparator sandbox. Where the host denies creation of user namespaces, `bash verify.sh --full-local` performs the same local comparison with `--inadvisably-no-sandbox`. Only use that option on trusted code. Neither local mode is a hosted verification or registry approval.

For an interactive inspection of the original sources, run

```sh
lake build
lake build Challenge
lake env lean Audit.lean
lake env lean -s65536 --run Examples.lean
lake env leanchecker --fresh Solution
```

The build of Challenge should report thirteen deliberate placeholders. The file exceeds the advisory limits of 300 lines and 32 KiB because it includes the record machine and its work and storage rules. It stays below 1,000 lines and 100 KiB. The compared theorems have identical statement content in [Solution](Solution.lean) and [Challenge](Challenge.lean), although their definitions are in separate modules.

## Reading the proof

| Topic | Main source locations |
| :-- | :-- |
| Sets, exactness and the rate | [Problem](Convolution/Problem.lean), [masks](Convolution/Masks.lean), [array conversion](Convolution/Arrays.lean) |
| Program, evaluator, work and space | [Semantics](Convolution/Semantics.lean), [determinacy](Convolution/Determinacy.lean), [allocation](Convolution/Allocation.lean), [space](Convolution/Space.lean) |
| Dictionaries and uniform programs | [Trie](Convolution/Trie.lean), [trie space](Convolution/TrieSpace.lean), [typed work](Convolution/Machine.lean), [compilation](Convolution/Compile.lean) |
| Signed refinement and equality queries | [Refine](Convolution/Refine.lean), [Solve](Convolution/Solve.lean), [decision](Convolution/Equality/Assemble.lean) |
| Prescribed ranks and deterministic cover | [Profile](Convolution/Cover/Profile.lean), [greedy search](Convolution/Cover/Complete.lean), [two levels of halving](Convolution/Cover/Combine.lean), [coverage](Convolution/Cover/Dispatch.lean) |
| Prime supply and certificates | [Supply](Convolution/Number/Supply.lean), [sieve](Convolution/Equality/Sieve.lean), [moments](Convolution/Equality/Certificate.lean), [batches](Convolution/Equality/Claims.lean) |
| Cyclic coefficients and subset convolution | [Rotations](Convolution/Transform/Translate.lean), [inversion](Convolution/Transform/Invert.lean), [carry](Convolution/Transform/Carry.lean), [work](Convolution/Transform/Up.lean), [cyclic](Convolution/Dense/Cyclic.lean), [ranked](Convolution/Dense/Rank.lean) |
| Shared products and corrections | [Action](Convolution/Share/Action.lean), [products](Convolution/Share/Product.lean), [matching keys](Convolution/Join/Keys.lean), [subtractions](Convolution/Join/Correction.lean) |
| Matrix and additive shifts | [Columns](Convolution/Fixed/Code.lean), [phase bound](Convolution/Number/Phase.lean), [choice](Convolution/Fixed/Choice.lean) |
| Cost and strict inequalities | [Band checks](Convolution/Rate/Clip.lean), [budget](Convolution/Rate/Budget.lean), [search costs](Convolution/Rate/Deterministic.lean), [final powers](Convolution/Rate/Certificate.lean) |
| Space reuse | [Assembly](Convolution/Stream/Join.lean), [evaluation](Convolution/Stream/Evaluate.lean), [powers](Convolution/Stream/Powers.lean), [recurrence](Convolution/Stream/Cost.lean) |
| Streaming | [Cost rules](Convolution/Flow/Gather.lean), [product samples](Convolution/Flow/Samples.lean), [filtered keys](Convolution/Flow/Right.lean), [reporting](Convolution/Flow/Debits.lean), [certification](Convolution/Flow/Layers.lean), [space estimates](Convolution/Reserve/Price.lean) |
| Serial reuse | [Charges](Convolution/Peak/Charges.lean), [serial calls](Convolution/Peak/Batch.lean), [query](Convolution/Peak/Queries.lean), [refinement](Convolution/Peak/Solve.lean) |
| Independent passes | [Patterns](Convolution/Reserve/Pattern.lean), [regions](Convolution/Reserve/Regions.lean), [tasks](Convolution/Reserve/Jobs.lean), [votes](Convolution/Reserve/Signals.lean), [costs](Convolution/Reserve/Rates.lean) |
| Witnesses | [Order](Convolution/Witness/Order.lean), [least index](Convolution/Witness/Decode.lean), [conversion](Convolution/Witness/Convert.lean) |

## Independent checks and paper

From the parent directory, run

```sh
sha256sum --quiet -c SHA256SUMS
bash verification/test.sh
bash paper/build.sh
```

[The reference implementation](../verification/reference.py) compares every output with an all-submasks oracle. It uses integer bit masks, retains multiplicities and groups duplicate splits. It checks duplicate readings and right-rank filtering. Cases include extreme signed weights, the single-entry case at dimension zero, ties, singular flip matrices, repeated primes, a forced second batch and cancelling residuals. Small prime pools and shorter searches make the tests feasible. Some tests score candidate filters directly and others recompute every score by ranked products. The recursive multiplier is tested independently against the quadratic sum through length 2048. Extra tests of the sequential split and witness packing include exhaustive pairs of arrays over small alphabets, negative ties, signed magnitudes up to 1,025 bits and a comparison with all submasks.

[Examples.lean](Examples.lean) runs a group of thirteen programs and schedules through the reference evaluators. Six of these return least witnesses. The tests compare the complete output lists, including the witness lists, with an independent bitwise submask oracle on 30 cases through dimension 5. In five of these the declared bound exceeds the necessary width. An independent scan tries each width in order and checks both sizes computed by `Header.prepare` for those 30 inputs and the dimension-10 test. A separate dimension-10 check exercises the quadratic and blockwise precision schedules with two equal groups and with four unequal groups of 512, 256, 128 and 128 outputs. It also evaluates the recursive product program through length 256 and exercises nested streaming, group order, signed cancellation, missing keys and fuel exhaustion. These executions of the signed array algorithms use the direct branches. The digit tests instantiate the family at four levels. The much larger fixed depth in the tenth and eleventh theorems is verified symbolically. Eight additional tests exercise the new precision gate, including both sides of the threshold at $n=0,1$. They run the full wide program, with the four-level instance for the ordinary branch. Eight tests run the same wide program directly below this threshold for Theorem 1.7. Separate tests of the digit program compare both directions of conversion with an independent prefix oracle in 12 cases. They exercise 44 serial scans and 17 searches for a center in 128-entry rows with a reduced prime list. Nine additional cases invoke the actual sharing and correction programs on a six-coordinate split. Independent sums over bit masks check the 18 cells, including singular maps and zero maps. The Python model exercises the sharing scheme at reduced parameters. These are empirical checks.

[The pass tests](../verification/passes.py) check the ten patterns and tail inequalities with exact rationals, probe ranks around all boundaries, and assign cuts to passes. On small instances they exercise two nested covers with reduced ranks, restrict tables to the chosen coordinates, check the emitted hits at successive thresholds and compare the merged result with all submasks. Empty passes are included.

[The rational checker](../verification/certificate.py) verifies the 4,290 color inequalities, 2,860 endpoint inequalities and strict powers for the main, joint and recursive bounds, using only integers and exact fractions. It also checks finite instances of the budget. The universal proof uses kernel-checked arithmetic in Lean, independently of these scripts.

[Precision tests](../verification/precision.py) check the signed carry identity, weighted counts with duplicate splits, repeated prime selection and a forced collision in every candidate of the first round. For a query with absolute values at most $2^r$ they use the first $2(r+2)$ primes from the search interval. Several calls compare the counts with the ranked product implementation. They also test the change of regimes and compare grouped minima and least indices to enumeration. An independent recursion with disjoint-pair leaves covers 135 arrays and 12,291 outputs at every depth through dimension 8. The Lean tests check 21 splits with the precision selector, using four levels on its ordinary branch.

[Wide digit tests](../verification/ultra.py) check 204 matrices using independent fraction-free rank computations, including a case requiring 96 halvings. They compare 90 complete signed convolutions to direct submask enumeration. The full digit counts are used eight times at or above the threshold and ten times below it. Other instances use shorter streams. Another 6,192 tests check numerical instances of the additive cost estimate. The tests also check equivalence of the selected and complete equation lists on the assignments encountered.

[Digit tests](../verification/digits.py) force the long branch on 50 small signed instances. They check the active rows at every tree node, compare the packed answer with all submasks and exercise a dominant pair of values, long leading runs of outliers and a vote with no success. The sample uses a prefix of the prime list. The separate equality certificates use exhaustive small moduli or the reduced prime search.

[Blockwise tests](../verification/blocks.py) check the guards on each individual cut and compare each prefix with direct minima. They exercise both exhaustive small moduli and products from reduced prime pools, along with ties, repeated tags, signed carries, empty and padded iterations, witness decoding and variable-length output groups.

[The PDF build](../paper/build.sh) uses three passes of pdfLaTeX without shell escape. The bibliography is part of the source. The archived PDF uses pdfTeX 1.40.25, Latin Modern, AMS, geometry, booktabs, microtype and hyperref. Timestamps and the trailer ID are suppressed. Use the same TeX installation and font maps for byte-for-byte reproduction. Different installations can produce a different binary. Verify the shipped checksums before rebuilding.

The [structured record](formalization.yaml) lists mathematical sources and automation. OpenAI Codex using GPT-6 developed the argument, proofs, manuscript and tests from the human problem description and checked them locally. The development has no separately claimed human or external review. It uses the [repository licence](../../LICENSE).
