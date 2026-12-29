# The Full Mordell–Lang Conjecture Proven in Positive Characteristic

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v3` (2026-12-29)  
**Permanent record:** https://mathpreprints.org/SGRBI.JAYGB  
**Preprint (Zenodo, v3):** https://doi.org/10.5281/zenodo.25767970  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25274890  
**Hexagon Math:** https://hexagonmath.org/2612.02789

## Abstract

We prove the full Mordell–Lang conjecture for every semiabelian variety over an algebraically closed field of positive characteristic p. Suppose a subgroup of finite rational rank meets an irreducible closed subvariety densely. Then a translate of that subvariety is the full inverse image of a subvariety over the algebraic closure of the prime field under a surjective homomorphism from a semiabelian subvariety onto a constant semiabelian variety. In this way, we remove the prime-to-p division condition from Hrushovski's theorem, with no condition on the Newton polygon, the constant part, or the dimension. Over a completed perfection, we compare the kernel of reduction with the special fiber in two ways: we use compatible division towers for points that leave compact sets, and we use a formal-group isomorphism for the compact part; we then separate the two loci by valuations of formal series.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_full-mordell-lang-positive-characteristic/tree/v1.13/lean (checked with `lake comparator` using `nanoda` 0.4.32). 9 of 22 checked statements are proved unconditionally (the annihilator, Frobenius-polynomial, adapted-basis, Tate-kernel, graded-piece, Frobenius-limit, derivative-ideal, projector, and companion-matrix steps of Lemma 2.2, Section 3.2, Section 5.1, Proposition 6.4, Section 7.1, Theorem 7.1, Lemma 7.2, and Section 8), and 13 (the counting, division-hull, scale-decomposition, index and exponent, stabilizer and surjectivity, directed-prime, formal-group smoothness, companion-shift, and metric-limit and tensor-independence implications of Lemma 2.1, Section 3.2, Section 5.1, Lemma 6.3, Proposition 6.4, Section 7.3, Lemma 7.2, Section 8, and Section 8.1) are proved from explicit counting, bijectivity, shrinking, scale-separation, index, stabilizer, surjectivity, directed-prime, formal-group-law, Frobenius-annihilation, and bounded and generic limit hypotheses established on paper in the geometric setting, passed as theorem inputs (not formalized in Lean, and not custom Lean axioms). Theorems A and B, Propositions 5.1, 6.2, 6.4, and 8.1, Lemmas 2.1, 6.1, 6.3, and 7.2, Theorem 7.1, and all geometric semiabelian-variety and formal-group steps are not formalized as stated.

Theorem numbers as in version 3 of the paper.

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_full-mordell-lang-positive-characteristic/

## Contents

- `paper/full_mordell_lang_v3.pdf`: the paper (v3, 21 pages).
- `paper/full_mordell_lang_v3.tex`: its LaTeX source.
- `paper/fig1_ml_landscape.pdf, paper/fig2_dual_comparison.pdf`: the figures.
- `lean/` and `comparator/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now. Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_full-mordell-lang-positive-characteristic/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_full-mordell-lang-positive-characteristic/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 05:27:28 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981282** (`2026-12-23 07:00:14 UTC`)
- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_full-mordell-lang-positive-characteristic/blob/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_full-mordell-lang-positive-characteristic/blob/main/timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-29 20:26:38 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982210** (`2026-12-29 20:41:32 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
