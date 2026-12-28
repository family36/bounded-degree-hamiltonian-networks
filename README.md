# Hamiltonian Boolean networks of bounded in-degree

**Keita Yamamoto** · **v2.0.0** · 28 December 2026 · Preprint · Not peer reviewed

[Read the paper and appendices](paper/main.pdf) · [LaTeX source](paper/main.tex) · [Lean theorem](formal/lean/D164Final.lean) · [Replay instructions](formal/README.md)

This revision gives an explicit bound of 164 in every positive dimension and 145 in sufficiently large dimensions. The [first edition](https://github.com/family36/bounded-degree-hamiltonian-networks/tree/cf90beb95e531d0dff4987a3694e893efa14258f) established the existence of an absolute bound.

## In plain words

Can a machine with `n` bits visit every possible bit string in one repeating tour if each new bit reads only a few old bits? A binary counter makes the tour, but its top bit has to know whether all the lower bits are one.

We change the order of the tour. A clock inside the machine selects successive instructions. A shorter clock can take over because one lap of its instructions performs one step of the previous machine, including advancing its clock. Every old clock becomes part of the data. This works from any setting of all the bits, even in the middle of an instruction.

## Four ways to read the paper

The [reading guide on page 6](paper/main.pdf#page=6) includes a table of contents with links to every section and appendix. From page 2 onward, the footers link back to the guide. The page numbers below also work in print.

| Goal | Where to start |
|---|---|
| See the idea | Read [pages 1–5](paper/main.pdf#page=1). Follow the arrows in Figure 1 on page 3, then trace the two columns of the clock example on [page 4](paper/main.pdf#page=4). |
| Derive the theorem | Follow [Sections 3–6, pages 7–20](paper/main.pdf#page=7). For a particular dimension, [Table 3 and the proof on page 20](paper/main.pdf#page=20) identify the seed, clock widths and readers. |
| Check the details | Pair Section 4 with [A–B, pages 24–31](paper/main.pdf#page=24), Section 5 with [C–E, pages 31–49](paper/main.pdf#page=31) and Section 6 with [F, pages 50–53](paper/main.pdf#page=50). The [independent logarithmic proof in H](paper/main.pdf#page=60) occupies pages 60–62. |
| Compare with Lean | Read the quantifiers and replay instructions in [Section 7, pages 20–21](paper/main.pdf#page=20), then use [G, pages 54–59](paper/main.pdf#page=54) to find each file and declaration. Start with [D164Final.lean](formal/lean/D164Final.lean). |

To check **164**, trace the three phase bits to [Lemma 5.3](paper/main.pdf#page=15). For 137, insert the [first reader costs](paper/main.pdf#page=38) in the [absorption bound](paper/main.pdf#page=12) and use [F.3](paper/main.pdf#page=51). For 24, check the [four lists and their extensions](paper/main.pdf#page=48). For **145**, start at [Table 2](paper/main.pdf#page=18) and check [D.3](paper/main.pdf#page=44), [F.4](paper/main.pdf#page=52) and [F.5](paper/main.pdf#page=53).

## Results

For **every positive dimension** `n`, there is a single synchronous Boolean map on `n` bits with one cycle of length `2^n` and **at most 164 essential inputs per output**. An input is essential if flipping it can change that output in some state. Self-dependence counts. The wiring may depend on the dimension and stays fixed during the tour. There is no external clock or designated initial state.

Put `A(p) = 4·3^p + 3`. These are guarantees for the constructions. Both endpoints of each indicated integer range are included.

| Dimensions | Input bound | How the bound is obtained |
|---|---:|---|
| 1–159 | `n` | Binary increment |
| 160–652 | 119 | 3 + 75 + 41 |
| 653–8750 | 144 | 3 + 100 + 41 |
| 8751 through `A(20) − 1` | 153 | 3 + 126 + 24 |
| `A(20)` through `A(186) − 1` | **164** | **3 + 137 + 24** |
| `A(186)` through `A(510) − 1` | 145 | 3 + 121 + 21, with one table step |
| `A(510)` and above | 145 | 3 + 121 + 21, by induction |

The three summands count phase bits, outer clock bits and a common set of data inputs for each output. The set works at every address and phase. At `A(186)` a 162-bit inner clock first fits the table construction. Its bits still belong to the state. Only the outer clock is charged in full to each data output.

In Section 6, `S` denotes the first width in a sequence of absorptions, `w` the last main clock width and `u` the sum of all main clock widths. Thus `u − w` clock bits have become data. The coloring `β` consists of fixed wiring constants. It consumes no state bits.

The best constant valid in every dimension lies between [4](https://github.com/family36/automata-bounded-single-cycle/tree/v1.0.1) and 164. Individual dimensions can have smaller optima. We leave optimality open. We impose no bound on out-degree and make no claim about efficient uniform generation or larger alphabets.

### What changed since version 1.0.0

The first edition answered the [binary bounded-degree question](https://arxiv.org/abs/2511.11174v1) with an unspecified absolute constant. This revision gives explicit bounds, illustrates the proof in the opening five pages and develops the clock argument before the construction. The new estimates use eight phases, a fixed input set per row, two different uses of trees and a schedule of clock widths. The independent one-clock bound `3⌈log₂ n⌉ + 20` is in Appendix H.

The proof now has 220 Lean modules. It retains the 74 modules of the first edition with some explanatory comment edits and adds 146 modules. [D164Final](formal/lean/D164Final.lean) is the new entry point. The replay checks the dependency closure and includes reproducible integer tables.

## Verification

- The paper proves the construction and the inequalities. Appendix G connects the arguments to the formal files and declarations.
- Lean 4.36.0 checks `ReturnFocus.D164Final.realizable` and `expanded` for 164. The bound 145 follows from two theorems in the same file, `middle` for `A(186) ≤ n < A(510)` and `upper` for `n ≥ A(510)`.
- [Target.Realizable](formal/lean/Target.lean) requires one map with bijectivity, reachability of all states from one point and the input bound. A finite permutation with such an orbit has only one cycle, so every point returns exactly at multiples of `2^n`. Section 3 explains this implication. The [earlier theorem](formal/lean/AllDimensions.lean) states the return times directly for an unspecified bound.
- The separate [integer checks](formal/arithmetic/check.py) cover finite ranges and switching points, with one example at `p = 510`. The induction in the paper and [W9Long](formal/lean/W9Long.lean) covers the whole infinite range. The arithmetic checks alone cannot establish the cycle or locality.
- The formal theorem does not check the exposition, the independent logarithmic argument, the small teaching examples or the literature discussion.

## AI use

OpenAI Codex agents contributed to the research, proof development, formalization, writing, figures, literature checks and verification. AI agents performed the detailed proof and computation checks. Gemini Neon High reviewed the preceding draft. Claude Opus 5.6 reviewed its first five pages. The full Claude session switched automatically to Opus 5.5, which read the manuscript source. The revised text has not been reviewed by those models. No line-by-line verification by the author is claimed. These checks are internal. This preprint has not received external peer review.

## Files and citation

Run the following from the directory containing this README. Use Python 3.10 or later with its standard library. Keep the supplied file bytes, including line endings.

```text
python -IB -X utf8 verify.py
python -IB -X utf8 formal/replay.py --arithmetic-only
python -IB -X utf8 formal/replay.py
python -IB -X utf8 paper/build.py ../build-v2
```

- [SHA256SUMS](SHA256SUMS) covers every supplied file except itself. The first command checks the listed bytes. The second command requires only Python.
- The full replay also runs the arithmetic checks. Install Lean 4.36.0 with `leanchecker` and select that toolchain on the command path. To select an installation explicitly and retain all reports, use `python -IB -X utf8 formal/replay.py --bin /path/to/lean/bin --out ../replay164`. Choose a fresh output directory. See [formal/README.md](formal/README.md) for limits and checks.
- The [PDF build](paper/build.py) uses pdfLaTeX and BibTeX with a full TeX Live installation, including Latin Modern, microtype, TikZ and hyperref. Choose an unused destination with an existing parent. The script copies the TeX sources and [bibliography](paper/refs.bib), runs the passes to settle cross-references and compares the rebuilt `main.pdf` with the supplied file. Different fonts and TeX versions may produce different bytes. The figures are drawn in the source.

Please cite Keita Yamamoto, *Hamiltonian Boolean networks of bounded in-degree*, version 2.0.0, preprint, 28 December 2026. See [CITATION.cff](CITATION.cff) and the [project repository](https://github.com/family36/bounded-degree-hamiltonian-networks).

[LICENSE](LICENSE) covers the Lean and Python code under MIT and the manuscript, documentation, data and results under CC BY 4.0.
