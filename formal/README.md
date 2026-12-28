# Replaying the bound of 164

The entry point is [D164Final.lean](lean/D164Final.lean). This directory
contains all 220 Lean modules needed to build it, the integer checks and
their expected tables. It can be copied on its own.

## Run

Use unoptimized Python 3.10 or later and the official **Lean 4.36.0**
toolchain, including `leanchecker`. The [toolchain file](lean-toolchain)
selects the release with commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`.
Install the toolchain before running the checks. The proof uses Lean's
bundled libraries and Python's standard library. All checks run locally.

From this directory, with Lean on PATH, run

```text
python -IB -X utf8 replay.py
```

This first reproduces the integer tables and then rebuilds the proof in a
temporary directory. A successful run ends with `PASS  220 modules, 1037
type queries, 2152 axiom reports, fresh kernel replay.` The earlier
`PASS arithmetic only` line confirms just the numerical checks. A nonzero
exit means the requested replay did not complete successfully.

For a specific installation or a persistent record, pass one or both
of the following options. Replace the sample path with the directory
containing the **actual** Lean and leanchecker executables. On Windows,
a path such as `D:/Lean/bin` works.

```text
python -IB -X utf8 replay.py --bin /path/to/lean/bin --out ../replay164
```

Use a **new** output directory outside `formal` with an existing parent.
The script refuses to reuse it. It keeps its source snapshot, the
generated `obj` directory, the Lean messages in `build.log`, and
`arithmetic.log`, `goal.txt`, `built.json`, `kernel.log` and
`evidence.json`. The last file records the tool versions, timestamps,
counts, checker peak memory and SHA-256 digests. Without `--out` the
temporary files are removed on exit. Keep source bytes and line endings
intact when copying. [inputs.sha256](inputs.sha256) pins all inputs to
the run, including the two Python arithmetic files and the replay script.

The full command is designed for Windows, Linux with readable `/proc`,
and macOS. The local test platform was 64-bit Windows with Python 3.13.15.
Platform-specific memory accounting and the Lean binaries can affect
whether the replay fits the resource limits.

## What the Lean check does

1. Verify the input hashes. Trace imports from `D164Final`, require the exact
   local closure, and scan the sources for placeholders and prohibited
   declarations. The text scan supplements Lean's checks.
2. Compile each source in dependency order with a fresh local `LEAN_PATH`.
   The script runs one module at a time with `-j1 -M960 -DElab.async=false`,
   a 120-second timeout per invocation, and `--json` for line-by-line
   checking. It rejects warnings and errors, missing or duplicate replies,
   and any reported axiom outside `propext`, `Classical.choice` and
   `Quot.sound`. Counts refer to queries. Multiple files can query
   the same declaration.
3. Match the printed types of `standard`, `short`, `middle`, `upper`,
   `realizable`, `explicit_bound` and `expanded`, and the reduced values
   126, 137 and 164. Check the reported dependencies of the final results.
   The numerical lemmas `value`, `strict` and `maximum` report no axioms.
4. Run `leanchecker --fresh --verbose D164Final` with
   `LEAN_NUM_THREADS=1`, a 300-second timeout and a 960 MiB checker
   memory limit monitored by the script. This replays the imported
   environment and the final module in a fresh Lean kernel environment.
   The tool uses the same Lean kernel. Check the inputs and object
   hashes again after replay.

## What is proved

In the namespace `ReturnFocus.D164Final`, `realizable` proves

```lean
∀ n : Nat, 1 ≤ n → Target.Realizable n 164
```

[Target.lean](lean/Target.lean) and `expanded` spell out the quantifiers.
For each positive dimension, a **single** Boolean map is bijective and
has an orbit visiting every state. Each output has at most 164 inputs
whose individual flip can change that output on some state. The test
ranges over all coordinates, including the output's own coordinate.
Every clock and temporary bit belongs to the same state.

[ClockCycle.run](lean/ClockCycle.lean) starts at time zero and iterates
the map once per step. A bijection on a finite set is a union of disjoint
cycles. The orbit in `expanded` meets every state, so there is only one
cycle. Thus every state returns exactly at multiples of `2^n`. This last
sentence is a consequence of the displayed conditions. The earlier
[AllDimensions.exact_cycle](lean/AllDimensions.lean) states the return
times directly for an unspecified common bound. Its 74 modules are
included in this release, with a few explanatory comment edits.
`D164Final` supplies the numerical bound.

The degree estimates for different dimensions refer to the constructions.
They do not establish the least possible degree. No bound on out-degree,
separate one-clock logarithmic argument, or efficient implementation
is certified by the final Lean theorem.

## Reading the proof by range

Let `A(p) = 4·3^p + 3`. Each upper endpoint in the table is excluded.

| Dimension | Bound | Source |
|---|---:|---|
| 1 ≤ n < 160 | n | [D299.addition](lean/D299Bridge.lean) |
| 160 ≤ n < 653 | 119 | [D9Low.interval and bands](lean/D9Low.lean), width 75 before weakening |
| 653 ≤ n < 8751 | 144 | [D9Low.bands](lean/D9Low.lean), width 100 |
| A(7) ≤ n < A(20) | 153 | [T12Standard.cycle](lean/T12Standard.lean) and [T12Capacity.capacity](lean/T12Capacity.lean) |
| A(20) ≤ n < A(186) | 164 | [T12Stage.cycle](lean/T12Stage.lean) and [T12Capacity.short_capacity](lean/T12Capacity.lean) |
| A(186) ≤ n < A(510) | 145 | [T12Table.middle](lean/T12Table.lean), with an inner 162-bit clock |
| A(510) ≤ n | 145 | [W9Long.upper](lean/W9Long.lean) and [D210Bands.tail](lean/D210Bands.lean) |

For the row count, [EightClock.degree](lean/D224Clock.lean) adds three
phase bits to the outer clock and the common data support. The mixed
alphabet uses [T12Phase.split_bound](lean/T12Phase.lean). At the largest
bound this gives `3 + 137 + 24 = 164`.
[T12Reader.cond_support](lean/T12Port.lean) allows the fixed root together
with the three ports. In [T12Reader.compile_signed](lean/T12Reader.lean)
the two exchanges for a nonzero target surround both half words and
contribute two instructions to the length bound.

## Integer checks alone

To check the tables without invoking Lean, run

```text
python -IB -X utf8 replay.py --arithmetic-only
```

[check.py](arithmetic/check.py) uses [capacity.py](arithmetic/capacity.py)
to reconstruct five CSV files and [arithmetic.txt](arithmetic/arithmetic.txt).
It compares each result byte for byte with the supplied value. Read large
integers as strings or arbitrary-precision integers.

* [bounds.csv](arithmetic/bounds.csv) uses **inclusive** numerical endpoints.
  An empty final endpoint denotes the unbounded range. The addition row
  gives the maximum 159 over that row. The tag `A` denotes the tree reader
  for exponents 20 through 185.
* [dimensions.csv](arithmetic/dimensions.csv) gives the clock widths
  and the interval of suffix lengths for each exponent.
  [seams.csv](arithmetic/seams.csv) shows the neighboring dimensions at
  exponents 7, 19, 20, 185, 186, 509 and 510. The sum `u` includes the
  outer width `w` and the inner clocks. All three phase bits are separate.
* [standard.csv](arithmetic/standard.csv) lists the two admissible
  endpoints and the looser cap `r = 10·3^p − 1` used for a common estimate.
  [stages.csv](arithmetic/stages.csv) groups successive equal charges.
  The least exponent covering a charge can be smaller than the actual
  clock width.

The calculation covers the integers `p = 2,…,509` and one example at
`p = 510`. It checks all 8,591 grouped-mask suffixes and 1,473 sample
layouts of the initial word. For larger intervals it uses endpoints
and cost bounds. It does not enumerate the state space. The induction
in `W9Long` proves the unbounded range. The integer calculation alone
does not establish locality, restoration of borrowed bits or a cycle.
