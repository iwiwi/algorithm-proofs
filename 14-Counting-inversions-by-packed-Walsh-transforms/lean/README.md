# Verification guide

[Paper](../paper/main.pdf) · [Machine and claims](Challenge.lean) · [Proofs](Fast/Main.lean) · [Type and axiom audit](Audit.lean) · [Comparator selection](comparator.json)

## What is proved

The input is an ordered list of $n$ unsigned integers. The answer is the number of ordered index pairs $0\le i<j<n$ whose first value is strictly larger. A permutation uses values $0,\ldots,n-1$. Subtracting one from each key of a one-based permutation preserves the count. The empty input and repeated word keys are covered.

Write $K=1+\lfloor\log_2 n\rfloor$, $H=1+\lfloor\log_2 K\rfloor$, and $J=1+\lfloor\sqrt{\lfloor\log_2 H\rfloor}\rfloor$, with $\lfloor\log_2 0\rfloor=0$. Put $J_* = 1 + \lfloor\log_2 \lfloor\log_2 H\rfloor\rfloor$. The main time budget satisfies

$$
T^4 H \le (n+1)^4 K^2\,2^{\min(512J,2^{21}J_*^2)}.
$$

All eight names are in namespace `Inv.RAM`. A fixed program is chosen before the input list. None needs a table or parameter as advice.

| Claim in [Fast/Main.lean](Fast/Main.lean) | Guarantee |
| :--- | :--- |
| `exact_inversion_bound` | Permutations, $16(K+1)$-bit words, 32 banks with $16\cdot2^K$ cells each, and the displayed inequality. |
| `exact_word_inversion_bound` | Same resources for arbitrary words of this width. The program computes stable ranks and charges their cost. |
| `division_free_inversion_bound` | Same input range, words eight times as wide, three times the bank capacity, and a fixed multiplier on the right. No quotient or remainder appears anywhere in the code. |
| `multiplication_free_inversion_bound` | Same input range, words eight times as wide and four times the original bank capacity. Only addition, truncated subtraction, comparison, shifts and memory are needed. The right side gains a fixed multiplier. |
| `exact_word_inversion_vector` | Same resources as `exact_word_inversion_bound`. In the same run, cell $i$ of bank 9 receives the number of earlier keys strictly greater than key $i$. |
| `multiplication_free_inversion_vector` | All entries and the total with the instruction and space bounds of `multiplication_free_inversion_bound`. |
| `offline_rectangle_bound` | Closed rectangles on unsigned coordinates of the same input width, with multiplicity. The combined length is $n$. Bank 5 receives all counts in order. The restricted machine has $256(n+1)$ cells per bank and a fixed multiplier in the time inequality. |
| `every_fixed_loss` | A single program without multiplication, division or remainder. For every integer $Q\ge1$ and $D\ge0$, eventually $D T^{4Q} H^Q\le(n+1)^{4Q}K^{2Q}H$. This implies little-o relative to every fixed positive exponent loss. |

The first seven claims bound the full address space. The first two use at most $32(n+1)$ cells per bank. The next two allow $96(n+1)$ and $128(n+1)$ cells per bank respectively. The vector claims allow $32(n+1)$ and $128(n+1)$ cells per bank. The time is deterministic, worst case and includes the preparation of all tables and the circuit search. The eighth claim quantifies eventual performance separately. The preprint comparison and interpretation of asymptotic notation are mathematical commentary.

## Proof map

1. [Machine](Inv/Machine.lean) defines a finite language with fixed register names, 32 banks and checked operations. [Problem](Inv/Problem.lean) defines the exact double sum. [Determinism](Inv/Determinism.lean) shows that a checked derivation implies the same final memory and an upper bound on the deterministic interpreter's charge. The interpreter corollary is `exact_inversion_execute`.
2. [Splitting](Inv/Split.lean) and [binary splitting](Inv/Binary.lean) justify stable regrouping and cross products. [Program](Inv/Program.lean) gives the binary implementation for the initial size range.
3. [Circuit](Fast/Circuit.lean), [Axis](Fast/Axis.lean), [Batch](Fast/Batch.lean), [Transfer](Fast/Transfer.lean) and [Factor](Fast/Factor.lean) lead to [the first Walsh bound](Fast/Recurrence.lean). The [commutator polynomial](Fast/CBand.lean), [block selection](Fast/CSelector.lean), [iterated conjugation](Fast/CMarkCost.lean), [supported terms](Fast/CClass.lean), [two representations](Fast/CDouble.lean) and [recursive weighted sums](Fast/CSupply.lean) lead to [the sharper bound](Fast/CRecurrence.lean). [CBest](Fast/CBest.lean) combines the two. Noncomputable basis choices, covers and similar witnesses occur in the mathematical existence proof. The code finds a witness by finite search.
4. [Descriptor](Fast/Descriptor.lean) defines the circuit verifier. [Witness](Fast/Witness.lean) proves that a description exists. [Verify](Fast/Verify.lean) and [Install](Fast/Install.lean) implement the searches. [Term](Fast/Term.lean), [Compiler](Fast/Compiler.lean) and [Fill](Fast/Fill.lean) account for all scalar calculations and complete tables, including unused entries.
5. [Packed](Fast/Packed.lean) proves the block transpose. [Reorder](Fast/Reorder.lean), [AllBatches](Fast/AllBatches.lean) and [Rounds](Fast/Rounds.lean) preserve the stable streams and accumulated count. [Program](Fast/Program.lean), [Sorting](Fast/Sorting.lean), [RateBound](Fast/RateBound.lean) and [Time](Fast/Time.lean) assemble the fixed programs and budgets.
6. [Reciprocal](Fast/Reciprocal.lean), [Arithmetic](Fast/Arithmetic.lean), [Simulation](Fast/Simulation.lean) and [Reduced](Fast/Reduced.lean) remove division and remainder, with explicit startup and word bounds.
7. [Product](Fast/Product.lean), [SquareTable](Fast/SquareTable.lean), [Restricted](Fast/Restricted.lean) and [ShiftTime](Fast/ShiftTime.lean) remove multiplication by a second translation. Both use the cost proof in [Expansion](Fast/Expansion.lean), charging every repeated occurrence. [Loss](Fast/Loss.lean) absorbs the excess factor at a threshold used only in the proof.
8. [Vector specification](Inv/Vector.lean) gives the individual prefix sums. [Residue recovery](Fast/VRecover.lean) proves the rotating-counter error bound. [Refinement](Fast/VRefine.lean), [table recipes](Fast/VRecipes.lean), [packed updates](Fast/VCompute.lean) and [group processing](Fast/VParent.lean) prove the stable splits. [Extraction](Fast/VUnpack.lean) and [recovery](Fast/VCorrect.lean) give the exact RAM scan. [Rounds](Fast/VRounds.lean), [program](Fast/VProgram.lean), [time](Fast/VTime.lean) and [translation](Fast/VRestrict.lean) finish the vector proof.
9. [Planar inputs](Inv/Plane.lean) defines the filter and coordinate layout. [Memory extension](Fast/GFrame.lean) isolates the saved data. [Stable tie order](Fast/GOrder.lean), [pair counts](Fast/GPairs.lean), [masking](Fast/GMeasure.lean) and [subtraction](Fast/GRecover.lean) give a [corner job](Fast/GCorner.lean). [Four corners](Fast/GFour.lean), [output](Fast/GOut.lean) and [inclusion and exclusion](Fast/GReturn.lean) give the closed rectangle theorem.

## Build and replay

Use the toolchain in [lean-toolchain](lean-toolchain) and the exact revisions in [lake-manifest.json](lake-manifest.json). Mathlib is pinned to `b19a33db3379b26e9dd8e640ee93c4f0548fca0a`. The solution uses Mathlib. The independent statement imports only Std. No external certificate or generated file is needed.

Run from this directory in a clean checkout. The scripts use Bash and Python 3.10 or newer. The first build needs the dependencies available to Lake. A matching Mathlib cache can be used. There is no need to update the manifest.

```sh
python3 -I -B ../verification/audit.py contents
export LEAN_NUM_THREADS=2
bash verify.sh --fresh
bash ../verification/replay.sh
```

The optional `contents` check compares all files with [SHA256SUMS](../SHA256SUMS), excluding local `.git` and `lean/.lake` directories, and verifies the local Markdown links. The checksums can also be checked with `sha256sum -c SHA256SUMS` from the project root.

[verify.sh](verify.sh) checks module headers across the package, runs `lake build` and `lake build Challenge`, then runs `lake env lean Audit.lean`. Each of the eight intentional holes in [Challenge](Challenge.lean) emits one warning. The proof modules import none of these holes. The [audit script](../verification/audit.py) checks the reported axioms against `propext`, `Classical.choice` and `Quot.sound`, and compares fully elaborated types from separate Lean processes. The `--fresh` option adds `lake env leanchecker --fresh Fast.Main`. The [replay script](../verification/replay.sh) creates a temporary export of just the eight theorems with their dependencies and runs the Lean kernel, verified con-ron and NanoDa on it.

### Comparator

For the standard sandboxed command, use another clean copy without `.lake` on Linux with bubblewrap and working unprivileged user namespaces. Run as an unprivileged user.

```sh
lake comparator --config comparator.json --json
```

A local check also used the pinned PalomarSubmission tools to isolate the Challenge with the installed Std, build its canonical alias and export both closures. Comparator accepted these exports. The local host blocked bubblewrap, so the export comparison ran with sandboxing disabled. This leaves sandboxed preflight unverified. Lean, con-ron and NanoDa accepted the real export separately. A deliberately mistyped diagnostic copy failed Comparator, Lean and con-ron. NanoDa stopped with an assertion on that negative input. Local checks do not imply hosted verification, editorial review, acceptance or registration.

## Executable checks

After the build, run `bash ../tests/run.sh --exhaustive`. A C++20 compiler supporting `__uint128_t` is needed. [EmitProgram.lean](../tests/EmitProgram.lean) exports the actual finite program syntax. Test code is independent of the proof and is never imported by the solution.

- [C++ simulation](../tests/check.cpp) checks both permutation programs and every output entry against direct pairs for all 409,114 permutations through size 9 and 210 larger seeded and structured cases through size 16,385. The [translator](../tests/translate.py) traps if the out-of-range large branch is selected.
- [Word tests](../tests/check_words.py) check both full programs on 5,552 word-key cases, including ties and values at the limits, and inspect the stable ranks.
- [Packed tests](../tests/check_fast.py) run reduced-parameter counting bodies with wider words, sparse tables and a butterfly circuit, including every permutation of size 8 for both counting bodies. They check transposes for digit widths 1 through 4 and sample 160 actual compiled table entries. No experiment reaches the full large-input search.
- [Independent vector reference](../tests/check_vector.py) checks every permutation through size 8, tied and structured keys, residue wraparound and 512 offline dominance instances against direct enumeration.
- [Rectangle tests](../tests/check_rectangles.py) compare all 72,072 combinations of a closed grid box and a multiset of up to five points on a three-by-three grid with direct filtering. The interpreter also runs the surrounding RAM code on 13 inputs. A Lean equality checks the schedule with the restricted jobs. The test runs use the ordinary ranking and vector jobs in the same slots and check their narrower bounds.
- [Arithmetic tests](../tests/check_arithmetic.py) check the two startup tables at test sizes and 32,627 quotient and remainder pairs. The [product tests](../tests/check_product.py) check the added square table and 322 full products from the actual 128-by-128 limb expansion. Equal pure expressions are shared for value tests. A product of two register operands uses 43,041,665 expression nodes before sharing and 132,490 after. The tests do not run the entire translated counting program or measure its time.
- [Walsh tests](../tests/check_walsh.py) check the signed swap, multiple errors and shared transforms. The [commutator tests](../tests/check_commutator.py) check the polynomial identity for three support widths and two consecutive updates in both representations. The [selector tests](../tests/check_selector.py) check two weighted sums and individual block conjugations on 116 label pairs. A [separate reference](../tests/packed_reference.py) checks direct counts, repetitions, partial batches and guard fields.

## Provenance

The [metadata](formalization.yaml) identifies the mathematical sources and related independent Lean work. A human supplied the research problem and leads. An OpenAI Codex agent developed the proof, code, tests and manuscript. No human endorsement or independent review is claimed. The repository licence is Apache-2.0. Takuya Akiba is the author and responsible maintainer.
