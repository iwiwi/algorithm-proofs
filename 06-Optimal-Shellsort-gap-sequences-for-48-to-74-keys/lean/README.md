# Optimal Shellsort gaps for 48 keys in Lean

[Independent statement](Challenge.lean) · [Proof](Solution.lean) · [Axiom audit](Audit.lean) · [Manuscript, Section 5](../paper/main.pdf#page=8) · [Metadata](formalization.yaml)

**`Shellsort.optimal48` proves that the least possible worst-case cost is 418 comparisons, attained by exactly `(26,9,7,4,1)` and `(47,26,9,7,4,1)`.** Both universal bounds include the computation in the Lean proof. This project has no dependencies beyond the pinned Lean 4.37.0 toolchain. All necessary certificate data are included or generated during elaboration.

## Statement

A reduced table is a strictly decreasing list of positive gaps below 48 ending in 1. It must be fixed for all input permutations. [Challenge.lean](Challenge.lean) imports only `Init`. It spells out the model independently of the solution.

- `Reduced` passes each chosen gap as the strict upper bound on the next. Its terminal singleton must be 1.
- `Input` is a permutation of `List.range 48`. Replacing any 48 distinct keys by their ranks preserves every comparison result.
- `back` compares the inserted key with the largest remaining sorted predecessor. Shifting costs one comparison. Stopping at a smaller predecessor also costs one. Exhausting the chain costs nothing further.
- `chain` folds this insertion over one residue class. `pass` interleaves the sorted chains and sums their comparisons. `cost` feeds each resulting array into the next pass in the given order. Distinct residue classes do not interact during a pass.

The theorem first proves both displayed lists valid. Then it states, for **each** reduced list, that some input costs at least 418 and that the cost on **every** input is at most 418 if and only if the list is one of the two displayed. With integral costs, every other list consequently has an input costing at least 419. This formulation proves the minimum, attainment and completeness of the ties together.

The only deliberate `sorry` is the question in `Challenge.lean`. [Solution.lean](Solution.lean) imports the proved results and supplies the entire proof. It never imports the Challenge. The permission list in [comparator.json](comparator.json) is `propext`, `Classical.choice` and `Quot.sound`. No native evaluation axiom is used.

## Reading the proof

Start with [Demo.lean](Shellsort/Demo.lean). `Shellsort.Demo.optimalThree` proves that for three keys the optimum is 3 and the unique minimizing table is `[1]`. It proves the completeness of the input enumeration and covers both possible tables. This demonstration was checked before scaling to 48.

### Lower bound and exclusions

[Codes.lean](Shellsort/Codes.lean) proves that all reduced lists have a 46-bit code. Gap 2 is the most significant bit and gap 47 the least significant. [Witnesses.lean](Shellsort/Witnesses.lean) contains inputs and kernel evaluations at the two winning codes, 10170484654080 and 10170484654081.

For every other code, the proof exhibits a permutation with cost at least 419. The [60 blocks](Shellsort/Blocks) contain 968,545 interval examples. Within an interval the low bits can vary, representing passes executed before the common suffix. The checker proves that these passes leave the example unchanged, verifies the minimum charge justified by the left endpoint, simulates the fixed passes and checks the final permutation of ranks. [Parallel.lean](Shellsort/Parallel.lean) and [Sweep.lean](Shellsort/Sweep.lean) prove this bit-parallel test correct for each lane. The coverage proof uses the endpoints of consecutive intervals and handles the upper endpoint $2^{46}$ separately. [Cover.lean](Shellsort/Cover.lean) joins the blocks. [Lower.lean](Shellsort/Lower.lean) finishes both universal lower statements.

[Intervals.lean](Intervals.lean) decodes compact text into proposed data. [Decode.lean](Shellsort/Decode.lean) elaborates it to terms built from data constructors and natural-number literals. These steps can supply bad examples but cannot certify them. The [regeneration instructions](../verification/README.md#regenerating-the-lean-intervals) allow a byte-for-byte comparison with a conversion from the general lower certificate.

### Upper bound for every input

[Lead.lean](Shellsort/Lead.lean) proves the cost of gap 26 is 22 and the optional gap 47 adds one and forces the ordered endpoints after gap 26. We prove a bound of 418 from gap 26 onwards, strengthened to 417 for ordered endpoints.

1. [Pass.lean](Shellsort/Pass.lean), [Insertions.lean](Shellsort/Insertions.lean), [Prefix.lean](Shellsort/Prefix.lean), [Marked.lean](Shellsort/Marked.lean) and [Later.lean](Shellsort/Later.lean) turn actual executions into a sum over ranks. Just after gap 9, each threshold fills an initial segment of every chain. Its highest rank is at the tip of its own segment. The cost and position of that rank through gaps 7, 4 and 1 are determined by these counts.
2. [Groups.lean](Shellsort/Groups.lean) and [Index.lean](Shellsort/Index.lean) encode every threshold set by nine pairs of counts. Each increase has a proved predecessor address. [Losses.lean](Shellsort/Losses.lean) proves a lower bound on the comparisons saved against the 105 gap-9 chain indices. A condition involving the last position accounts for the stricter endpoint bound.
3. The table stores twice an upper bound with an extra bit to retain a strict inequality. [Walk.lean](Shellsort/Walk.lean) proves the induction on ranks, starting with $2(22+105)+1=255$ and ending at 836. [Upper.lean](Shellsort/Upper.lean) applies the resulting inequalities to the two original executions.
4. [Hints.lean](Hints.lean) computes proposed labels in mixed-radix order. [Loader.lean](Shellsort/Loader.lean) produces arithmetic terms for the columns in [Table.lean](Shellsort/Table.lean). Neither file is an oracle. [Planes.lean](Shellsort/Planes.lean), [Price.lean](Shellsort/Price.lean), [Pages.lean](Shellsort/Pages.lean) and [Bellman.lean](Shellsort/Bellman.lean) prove that zero error bits imply every required scalar inequality. [Tests](Shellsort/Tests) checks 486 pages of 810,000 states by kernel reduction. [Checks.lean](Shellsort/Checks.lean) and [Data.lean](Shellsort/Data.lean) assemble the full certificate, including the endpoints.

There are 4,207,788,000 allowed transitions. For a digit with radix 10, 9 or 6, the numbers of choices permitting a reverse start step are 6, 6 and 3 respectively. The counts for a reverse target step are 6, 5 and 3. For each fixed value of a digit of radix $d$, there are $393{,}660{,}000/d$ choices for the other digits. Thus the edge count is $393{,}660{,}000(4\cdot12/10+4\cdot11/9+6/6)$.

No transition satisfying the digit conditions is pruned. The proof gives sufficient inequalities for a superset of the actual paths. It does not require showing that every projected path is realized by some input.

## Verify

From this directory, use a clean copy and the pinned toolchain. The local native compiler shipped with Lean speeds up the two pure Lean data generators. The proof uses `decide +kernel` for the data checks.

```sh
export LEAN_NUM_THREADS=3
lake build Shellsort.Demo
lake build Challenge Solution
lake env lean --trust=0 Audit.lean
```

The last command prints the exact type and axiom lists. Every listed theorem should have only the three permitted axioms. The [audit](Audit.lean) checks the main result, the demonstration and the intermediate statements used above. The main result is independent of how the data were generated.

An optional [wider audit](closure.py) uses Python 3.10+ to generate a temporary Lean module inside `.lake`. It imports every project module in Solution and the demonstration with private declarations visible. It queries Lean's `collectAxioms` for each project declaration, including generated helpers. It excludes the Challenge and audit scripts. On the pinned build it checks 2,900 declarations, including 1,945 theorem entries, in 176 modules. This is an audit of the axiom lists recorded by Lean. Independent proof replay is described below.

```sh
python3 -B closure.py
```

To check the independent Challenge and the Solution together, start in **another clean copy** with no `.lake`. Lake Comparator needs a Linux host with working bubblewrap user namespaces for a sandboxed run.

```sh
LEAN_NUM_THREADS=3 lake comparator --json
```

The repository-relative Lean project directory is `06-Optimal-Shellsort-gap-sequences-for-48-to-74-keys/lean`. The nested files are [comparator.json](comparator.json), [formalization.yaml](formalization.yaml), [lean-toolchain](lean-toolchain), [lakefile.toml](lakefile.toml) and [lake-manifest.json](lake-manifest.json). The single comparison target is `Shellsort.optimal48`. Local checks do not establish a registry verdict.

### Independent export check

[export.sh](export.sh) runs the pinned exporter with the same declaration list as the 4.37.0 Comparator for this target. Run it once per fresh build. It saves the two exports under `.lake/exports`, outside the source tree tracked by Git. The optional replay commands use executables bundled with this toolchain.

```sh
bash export.sh
cd .lake/exports
sha256sum -c ../../exports.sha256
con-ron --jobs=2 --verified Solution.ndjson
con-ron --verified --jobs=4 --compare Challenge.ndjson Solution.ndjson
nanoda_bin nanoda.json
```

The first `con-ron` invocation verifies the solution. The second invocation repeats the proof check with four workers and also checks the challenge against it. NanoDa checks only the solution. Its configuration follows Lake, which ignores unlisted axioms when loading the environment and rejects any proof that needs them. The separate Comparator run checks the requested declaration and its permitted dependencies.

### Resource measurements

A clean three-thread build of Challenge, Solution and the demonstration on an Intel Core i9-12900K took 790.16 seconds. GNU time recorded a maximum resident set of 3,990,416 KiB for one process. Sampling the process tree about once a second gave a peak summed RSS of 10,499,516 KiB and proportional set size of 9,598,960 KiB. Sampled allocated project space, including the source, reached 773,603,328 bytes. These figures exclude the toolchain, exported proofs and independent checks. System load and the number of parallel jobs affect them.

The [export digests](exports.sha256) are for Lean 4.37.0 on x86-64 Linux. The build using [export.sh](export.sh) and the separate source build by Comparator produced byte-identical exports. The challenge uses 1,189,652 bytes and the solution uses 1,492,137,359 bytes. Export from an existing build took 824.22 seconds with peak single-process RSS of 1,873,076 KiB. Digests identify the local files. The proof checks must still be run.

The following independent checks of the 48-key exports succeeded locally. The resident set sizes in this table are single-process peaks recorded by GNU time. These runs used the checker binaries bundled with the pinned toolchain.

| Check | Workers | Seconds | Peak KiB |
|---|---:|---:|---:|
| `con-ron --verified` on Solution | 2 | 2,288.15 | 4,342,408 |
| `con-ron --verified --compare` on both files | 4 | 1,203.81 | 7,048,384 |
| NanoDa on Solution | 4 | 766.90 | 6,451,536 |

Both `con-ron` runs accepted 6,032 solution declarations. The comparison run justified the single target `Shellsort.optimal48` in the Challenge.

A separate local Lake Comparator run from clean sources also accepted the comparison. Dependency resolution, both builds, both exports, statement comparison, the axiom check and Lean's default kernel replay succeeded. The run took about 5,070 seconds with `LEAN_NUM_THREADS=3`. The maximum RSS of one process was 5,623,644 KiB. Sampled aggregate RSS reached 10,733,616 KiB and sampled disk allocation reached 2,267,541,504 bytes including exports. These disk measurements exclude the toolchain.

The test host denied the bubblewrap user-ID mapping. For the local check on our own sources we used `--inadvisably-no-sandbox`. Use the sandboxed command above on a host that supports it.

## Scope and licence

This is the first row of Theorem 1.1 in the [accompanying manuscript](../paper/main.pdf). The [general computation](../verification/README.md) through 74 has a separate, pruned upper algorithm and larger exclusion files. There is no formal claim here for sizes 49 to 74 or for the asymptotic order.

[Lee](https://arxiv.org/abs/2112.11127v1) established smaller optima. [Dokken](https://hexagonmath.org/2612.00609v1) established exact results through 47. We apply his rank-threshold and locality ideas to the next size. The coverage proof, the paired-count bounds and the bit-parallel kernel checks were developed in this project. [Kazeshima's related work](https://github.com/Kazeshima/solved-problems/tree/main/problems/shellsort-minimax) covers the soundness of a different checker and includes a full five-key instance. Its numerical certificates for 17 through 23 were checked externally. We found no earlier proof for 48 keys among the public sources checked through 18 December 2026.

The repository's root Apache-2.0 licence applies.
