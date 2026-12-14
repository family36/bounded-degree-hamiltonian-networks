# Hamiltonian Boolean networks of bounded in-degree

**Keita Yamamoto** · [Research preprint (PDF)](paper/main.pdf) · [LaTeX source](paper/main.tex) · [Lean theorem](formal/lean/AllDimensions.lean) · [Reproduction](formal/README.md)

Can one fixed synchronous Boolean map visit every state exactly once per cycle while each output reads only a bounded number of input bits?

**Result.** There is an absolute integer `d ≥ 1` such that for **every** `n ≥ 1` one can choose a map on `n` bits that is a single cycle on all `2^n` states and has at most `d` essential inputs per output. Self-dependence counts. The wiring may depend on `n`; out-degree is unrestricted. All clock, data and temporary bits are part of the state. There is no prescribed initial state.

This gives a positive answer to the binary bounded-degree question in [Aracena et al.](https://arxiv.org/abs/2511.11174v1), and rules out both their stated divergence conjecture and the proposed positive linear lower bound. The paper also gives a simpler one-clock argument with an explicit bound of `3 ceil(log₂ n) + 20`. The uniform constant is much larger; we do not optimize it.

## Reading the proof

1. [One clock](paper/logarithmic.tex) gives the logarithmic bound by correcting a simultaneous ring update to binary increment.
2. [Hardware](paper/hardware.tex), [the ring](paper/ring.tex) and [the seed](paper/seed.tex) produce an initial program with a single exceptional letter and a short address decoder for that very program.
3. [Clock absorption](paper/step.tex) turns the current clock into ordinary data. The product of the new program acts as one step of the old clocked network on **all** states.
4. [Closure](paper/closure.tex) chooses one static coloring for all program tables, bounds the union of the input sets and accounts for every bit in the requested dimension.

The earlier [parity lower bound](https://github.com/family36/automata-bounded-single-cycle) concerns bijections of in-degree at most three. The [odd-bijection construction](https://github.com/family36/bounded-indegree-odd-bijections) supplies a precursor to the ring. Neither result alone supplies single cycles of bounded in-degree in every dimension.

## What is verified

[Lean 4.36.0](formal/README.md) checks the general, all-dimensions existence theorem without additional hypotheses. The [replay report](formal/replay.txt) ends with the exact statement and its axiom dependencies. The separate one-clock layout and its small numerical bound are a paper argument, not a dependency of this formal proof.

To rebuild the manuscript, run `latexmk -pdf main.tex` in `paper/` with a standard TeX Live installation. For a manual build use pdfLaTeX, BibTeX, then pdfLaTeX twice. The [references](paper/refs.bib) include links to the cited sources. The [SHA-256 manifest](SHA256SUMS) covers all tracked files except itself, with checksums of the distributed files rather than a promise of identical PDF metadata across TeX installations. From the root of a clean checkout, use `sha256sum -c SHA256SUMS` where available.

## Review, attribution and licensing

This is a research preprint for review, not an externally peer-reviewed article. OpenAI `gpt-6.3-astra` agents contributed to exploration, proof development, literature search, formalization, writing and review. Separate agents checked the statement, implementation interfaces and supporting files. These checks do not imply line-by-line human verification or establish priority.

See [CITATION.cff](CITATION.cff). Lean and Python code: MIT. Manuscript, documentation and results: CC BY 4.0. See [LICENSE](LICENSE).
