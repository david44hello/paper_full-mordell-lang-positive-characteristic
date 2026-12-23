# The Full Mordell–Lang Conjecture Proved in Positive Characteristic

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** v2  
**Permanent record:** https://mathpreprints.org/SGRBI.JAYGB  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25552944  
**Preprint (Zenodo, all versions):** https://doi.org/10.5281/zenodo.25274890  
**Preprint (Hexagon):** https://hexagonmath.org/2612.02789  

## Overview

This repository contains the manuscript *The Full Mordell–Lang Conjecture Proved in Positive Characteristic* (`paper/full_mordell_lang_v2.pdf`, standalone LaTeX source `paper/full_mordell_lang_v2.tex`, and figures `paper/fig1_ml_landscape.pdf`, `paper/fig2_dual_comparison.pdf`) together with its Apache-2.0 Lean 4 (`v4.35.0`) formalization (`lean/` and `comparator/`).

### Main Results

- **Theorem A (Full positive-characteristic Mordell–Lang conjecture):** For every semiabelian variety $G$ over an algebraically closed field $K$ of characteristic $p > 0$, every closed subvariety $X \subseteq G$, and every finite-rank subgroup $\Gamma \subseteq G(K)$ (with no restriction on $p$-power divisibility or Newton polygon), the Zariski closure of $X(K) \cap \Gamma$ is a finite union of cosets of algebraic subgroups and translates of subvarieties isotrivial over finite fields.
- **Theorem B (Dual Frobenius valuation comparison):** On sequences in finite-rank subgroups, opposite Frobenius depth regimes separate negative scales (controlled by the tower map) from positive scales (controlled by the formal-group isomorphism), forcing joint independence of special loci and yielding the decomposition of $X$.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_full-mordell-lang-positive-characteristic/tree/v1.13/lean (checked with `lake comparator` using `nanoda` 0.4.32). 9 of 22 checked statements are proved unconditionally (the annihilator, Frobenius-polynomial, adapted-basis, Tate-kernel, graded-piece, Frobenius-limit, derivative-ideal, projector, and companion-matrix steps of Lemma 2.2, Section 3.2, Section 5.1, Proposition 6.4, Section 7.1, Theorem 7.1, Lemma 7.2, and Section 8), and 13 (the counting, division-hull, scale-decomposition, index and exponent, stabilizer and surjectivity, directed-prime, formal-group smoothness, companion-shift, and metric-limit and tensor-independence implications of Lemma 2.1, Section 3.2, Section 5.1, Lemma 6.3, Proposition 6.4, Section 7.3, Lemma 7.2, Section 8, and Section 8.1) are proved from explicit counting, bijectivity, shrinking, scale-separation, index, stabilizer, surjectivity, directed-prime, formal-group-law, Frobenius-annihilation, and bounded and generic limit hypotheses established on paper in the geometric setting, passed as theorem inputs (not formalized in Lean, and not custom Lean axioms). Theorems A and B, Propositions 5.1, 6.2, 6.4, and 8.1, Lemmas 2.1, 6.1, 6.3, and 7.2, Theorem 7.1, and all geometric semiabelian-variety and formal-group steps are not formalized as stated.

## Repository Layout

| Path | Description | License |
| --- | --- | --- |
| `paper/` | Frozen `v2` PDF (`21` pp.), standalone LaTeX source, and figures | All rights reserved |
| `lean/` | Lean 4 (`v4.35.0`) proofs, claim map, audit log, and reproduction scripts | Apache-2.0 (`LICENSE-APACHE`) |
| `comparator/` | Independent `lake comparator` challenge harness (`22` targets) | Apache-2.0 (`LICENSE-APACHE`) |
| `SHA256SUMS` | SHA-256 checksums for top-level release files and paper artifacts | — |

## Acknowledgments

This work was done overwhelmingly by AI models, under author's supervision and steer, variously using Anthropic's Claude, OpenAI's ChatGPT and Google's Gemini. The author stands behind every result in this paper and assumes full responsibility for its correctness.

Copyright (C) Dave Goel 2026–now. See [LICENSE](LICENSE) and [LICENSE-APACHE](LICENSE-APACHE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 05:27:28 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981282** (`2026-12-23 07:00:14 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
