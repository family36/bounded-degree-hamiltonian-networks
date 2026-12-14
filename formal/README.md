# Replaying the all-dimensions theorem

The endpoint is [AllDimensions.lean](lean/AllDimensions.lean). The included proof uses only the libraries bundled with **Lean 4.36.0**. There is no Mathlib download, local project dependency or separate solver. The [toolchain file](lean-toolchain) pins the Lean version.

## Run

Install the pinned toolchain before starting. With Lean on PATH, from this directory run:

```text
lean --version
python -I -B -X utf8 replay.py
```

Use Python 3.10 or later. The script checks the Lean version, sets a fresh temporary `LEAN_PATH` for the local modules and builds the transitive closure of the theorem from source, sequentially. It uses `-j1 -M960 -DElab.async=false` and a 120-second timeout **per module**. The temporary object files are removed on exit. The script prints to standard output and does not replace the [reference run](replay.txt). That run checked 74 Lean files and 832 axiom reports. It is not a count of distinct theorems.

For each source, the report lists its SHA-256 and number of `#print axioms` results. Lean errors, warnings, missing reports and any reported axiom outside `propext`, `Classical.choice`, `Quot.sound` fail the replay. A textual placeholder check is supplemental; type checking and the final theorem's transitive axiom dependencies matter. The toolchain build string can differ by platform.

## Exact scope

`ReturnFocus.AllDimensions.exact_cycle` has no hypotheses. Its quantifier order is:

- one positive integer `d`;
- every positive integer `n`;
- a single function `f : (Fin n → Bool) → (Fin n → Bool)` that is injective and surjective, reaches any state from any other, returns from each state exactly at times divisible by `2^n`, and has at most `d` essential inputs at each output.

Essential inputs are counted by ranging over all coordinates, including the output index itself, and asking whether a flip can change that output. [ClockCycle.run](lean/ClockCycle.lean) is ordinary iteration from time zero. The intermediate `all_states` also covers the one-state zero-dimensional cube; the final theorem restricts to positive dimensions.

[Target.lean](lean/Target.lean) defines `Bounded` and `Weak`. The final theorems `bounded` and `weak_false` prove the former and negate the latter. For every natural multiplier `q` and threshold `N`, `arbitrarily_small` supplies a dimension at least `max(1,N)` and a Hamiltonian network with `q * inDeg < n` in every row. The real-valued limit and the negation of a positive linear lower bound follow mathematically from the uniform bound. They are not restated as real-analysis theorems in these files.

## Dependency guide

- [Ring](lean/Ring.lean), [Carry](lean/Carry.lean), [BeforeAfter](lean/BeforeAfter.lean) and [SeedLower](lean/SeedLower.lean): action on all input patterns and conjugacy of the initial product to increment.
- [Locality](lean/Locality.lean), [Alphabet](lean/Alphabet.lean) and [Wiring](lean/Wiring.lean): the fixed dictionary, physical row supports, tap placement and storage addresses.
- [Regions](lean/Regions.lean), [SeedVis](lean/SeedVis.lean), [Join](lean/Join.lean) and [Pitch](lean/Pitch.lean): reconstruct the same seed word and its address reader. The reader bound is a closed term independent of dimension.
- [Invariant](lean/Invariant.lean), [Synthesis](lean/Synthesis.lean), [Assembler](lean/Assembler.lean) and their imports: compile the next word while restoring temporary data. Comments about open obligations in earlier modules refer to intermediate interfaces, not remaining assumptions at the endpoint.
- [Hierarchy](lean/Hierarchy.lean), [Bridge](lean/Bridge.lean), [Plain](lean/Plain.lean) and [AllDimensions](lean/AllDimensions.lean): the size schedule, common coloring, clock extension, support bound and unconditional result.

This proof does not assume an earlier lower-bound result. It does not certify optimal constants, the separate one-clock argument in the paper, the prose itself or a machine-level implementation.
