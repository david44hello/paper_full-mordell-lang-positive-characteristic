# The Full Mordell–Lang Conjecture Proved in Positive Characteristic

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1.13` (December 16, 2026) — 21 pages, standalone manuscript with Lean 4 formalization.

## Overview

This repository contains the manuscript *The Full Mordell–Lang Conjecture Proved in Positive Characteristic* (`paper/full_mordell_lang_v1.13.pdf`, standalone LaTeX source `paper/full_mordell_lang_v1.13.tex`, and figures `paper/fig1_ml_landscape.pdf`, `paper/fig2_dual_comparison.pdf`) together with its Apache-2.0 Lean 4 (`v4.35.0`) formalization (`lean/` and `comparator/`).

### Main Results

- **Theorem A (Full positive-characteristic Mordell–Lang conjecture):** For every semiabelian variety $G$ over an algebraically closed field $K$ of characteristic $p > 0$, every closed subvariety $X \subseteq G$, and every finite-rank subgroup $\Gamma \subseteq G(K)$ (with no restriction on $p$-power divisibility or Newton polygon), the Zariski closure of $X(K) \cap \Gamma$ is a finite union of cosets of algebraic subgroups and translates of subvarieties isotrivial over finite fields.
- **Theorem B (Dual Frobenius valuation comparison):** On sequences in finite-rank subgroups, opposite Frobenius depth regimes separate negative scales (controlled by the tower map) from positive scales (controlled by the formal-group isomorphism), forcing joint independence of special loci and yielding the decomposition of $X$.

## Lean 4 Formalization (`lean/` and `comparator/`)

Theorems A and B themselves are not formalized: the geometry of semiabelian varieties and their formal groups is left to the paper. We verify **22 algebraic steps** of their proof in Lean 4 (`v4.35.0`, pure Mathlib, zero custom axioms, zero external-result assumptions), among them the counting and exponent steps of Lemma 6.3, the group calculations in Proposition 6.4, the ideal argument for smoothness in Lemma 7.2 after coordinate elimination, and the independence argument of Section 8.1, each with its geometric inputs stated explicitly as hypotheses.

- **`lean/`:** Self-contained Lean 4 package (`18` `.lean` files, `1,915` lines). See [lean/README.md](lean/README.md), [lean/WHAT_TO_READ.md](lean/WHAT_TO_READ.md), [lean/CLAIM_MAP.tsv](lean/CLAIM_MAP.tsv), and [lean/AUDIT.md](lean/AUDIT.md).
- **`comparator/`:** Challenge specification (`Challenge.lean` and `comparator.json`) independently checked with `lake comparator` (standard and `--paranoid`) using standalone `nanoda 0.4.32` (only `propext`, `Classical.choice`, and `Quot.sound`). See [comparator/README.md](comparator/README.md).

## Repository Layout

| Path | Description | License |
| --- | --- | --- |
| `paper/` | Frozen `v1.13` PDF (`21` pp.), standalone LaTeX source, and figures | All rights reserved |
| `lean/` | Lean 4 (`v4.35.0`) proofs, claim map, audit log, and reproduction scripts | Apache-2.0 (`LICENSE-APACHE`) |
| `comparator/` | Independent `lake comparator` challenge harness (`22` targets) | Apache-2.0 (`LICENSE-APACHE`) |
| `SHA256SUMS` | SHA-256 checksums for top-level release files and paper artifacts | — |

## Acknowledgments

This work was done overwhelmingly by AI models, steered by the author, variously using Anthropic's Claude, OpenAI's ChatGPT and Google's Gemini. The author stands behind every result and claim in this paper and assumes full responsibility for its correctness.

Copyright (C) Dave Goel 2026–now. See [LICENSE](LICENSE) and [LICENSE-APACHE](LICENSE-APACHE).
