# Lean proofs: algebraic steps of the full Mordell–Lang conjecture in positive characteristic

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_full-mordell-lang-positive-characteristic).

This folder proves in Lean 4, with Lean's mathematical library, 22 algebraic steps of the paper's proof: the counting and Bézout steps of Lemmas 2.1 and 2.2; the Frobenius polynomial and the division hull (3) of §3.2; the scale decomposition, the comparison at the last differing index and the adapted basis of §5.1; the counting and exponent steps of Lemma 6.3 and display (12), the Tate-module kernel and the torsion adjustment of Proposition 6.4; the graded pieces of §7.1, the Frobenius limit after Theorem 7.1 and the directed family of §7.3; the smoothness argument of Lemma 7.2, including its derivation from the formal group law; and the companion matrix identities of Proposition 8.1 and the independence argument of §8.1. Every theorem is proved outright, with its hypotheses stated in full, from Lean's three standard axioms; no result of another paper is assumed. Theorems A and B themselves are not formalized.

What is proved, and what is outside the formalization: [WHAT_TO_READ.md](WHAT_TO_READ.md).

## How to verify

1. Install Lean's toolchain manager `elan`: <https://lean-lang.org/install/>.
2. In this folder, run

       bash scripts/check.sh

   It fetches the compiled Mathlib library, builds every proof, checks the hashes of the frozen statement files, and compares the axioms that Lean reports for each theorem with [AUDIT.md](AUDIT.md). It ends with these lines:

       Audited 22 distinct declarations across 22 mapped rows (27 unmapped).
       PASS Published AUDIT.md matches the permitted axiom reports.
       PASS Build, source scan and mapped declaration audit.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
