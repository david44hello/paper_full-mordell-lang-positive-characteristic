# What to read

This folder proves in Lean 4, with Lean's mathematical library (Mathlib), 22 algebraic steps of the proof of the full Mordell–Lang conjecture in positive characteristic, each in the generality in which the paper uses it. Theorems A and B themselves are not formalized: they concern semiabelian varieties, their subvarieties and homomorphisms, formal groups, points over valued fields and algebraic loci of sequences, and this folder does not construct these objects. Every Lean theorem here is proved outright, with its hypotheses stated in full; a hypothesis stands for a fact that the paper establishes or uses in the setting named in the theorem's description. No result of another paper is assumed, and the Lean files contain no axioms of their own.

The paper's claims are listed in [CLAIM_MAP.tsv](CLAIM_MAP.tsv): the Lean theorem for each formalized step, or what is outside the formalization. The statements are in [FullML/Paper/Statements.lean](FullML/Paper/Statements.lean) and the shared definitions in [FullML/Defs.lean](FullML/Defs.lean). [AUDIT.md](AUDIT.md) lists the axioms Lean reports for each theorem: only `propext`, `Classical.choice` and `Quot.sound`.

## Proved

Section 2 (specialness):

- `lemma_2_1_torsion_count` (proof of Lemma 2.1): for ℓ ≥ 2, t' ≤ t and g' ≤ g, if ℓ^{m(t+2g)} ≤ c · ℓ^{m(t'+2g')} for all m, then t' = t and g' = g.
- `lemma_2_2_annihilator` (proof of Lemma 2.2): if an additive endomorphism φ of an abelian group satisfies P(φ) = 0 for an integral polynomial P with no root of unity among its complex roots, and φ^m = 1 for some m > 0, then a nonzero integer annihilates the group.

Section 3.2 (division and compact modules):

- `sec3_2_frobenius_polynomial`: if P₁ ∈ ℤ[T] is monic with every complex root of absolute value √q, q ≥ 2 and d ≥ 1, then P₁ · (T^d − q^d) is monic, has nonzero constant term and has no root of unity among its complex roots.
- `sec3_2_division_hull` (display (3)): for a ℤ_p-module on which multiplication by p is injective, a ℤ_p-linear endomorphism F and a submodule M such that, for every a, some F^r M lies in p^a M: if [m] x ∈ M for an integer m ≠ 0, then F^r x ∈ M for some r ≥ 0.

Section 5.1 (scales):

- `sec5_1_scale_decomposition`: for an automorphism F of an abelian group and a subgroup M with F M ⊆ M and ⋂_{r ≥ 0} F^r M = 0, every nonzero x with F^r x ∈ M for some r ≥ 0 has a unique expression F^h w with h ∈ ℤ and w ∈ M \ F M.
- `sec5_1_last_index`: for positive scales s_{i,n} with s_{i,n}/s_{i+1,n} → 0 along a filter, and two coefficient lists c, c' that agree after the index j with c'_j < c_j, eventually Σ_i c'_i s_{i,n} < Σ_i c_i s_{i,n}. This compares one fixed pair of lists.
- `sec5_1_adapted_basis` (also §7.1): for a valuation v on a field K and a subfield of constants k with v = 1 on nonzero constants and with residue field k, every finite-dimensional k-subspace of K has a basis whose elements have pairwise distinct valuations.

Sections 6.2 and 6.3 (the uniform index bound and Proposition 6.4):

- `lemma_6_3_index_bound` (the counting step of Lemma 6.3): for a group Γ acting on a set, a subgroup Δ of index at most D, and a point whose Γ-orbit has as many elements as a finite abelian group A and whose Δ-orbit has at most as many elements as a subgroup I of A, the index of I in A is at most D.
- `lemma_6_3_exponent` (the end of the proof of Lemma 6.3): for a prime p, an abelian group killed by p^i and a subgroup I of index at most D ≤ p^c, every [p^c] x lies in I.
- `prop_6_4_eq12` (display (12) on geometric points): for an abelian group on which multiplication by p is surjective and subsets Y_i with [p] Y_{i+1} = Y_i and Y_i + [p^c] u ⊆ Y_i for every u killed by p^i (the bound (11)), Y_i = ([p^{i−c}])^{−1}(Y_c) for every i ≥ c.
- `prop_6_4_tate_kernel`: for sequences u with [p] u_{i+1} = u_i and u_0 = 0 (the elements of T_p A), u_c = 0 if and only if u = [p^c] v for another such sequence v.
- `prop_6_4_torsion_adjust`: if [N] x lies in a subgroup S on which multiplication by N is surjective, then [N](x − s) = 0 for some s ∈ S.

Section 7 (separation on compact modules):

- `sec7_1_graded_piece`: for a valuation with residue field the constants k, two elements a, b of the same valuation with b ≠ 0 satisfy v(a − r b) < v(b) for some constant r: each graded piece has dimension at most one over k.
- `thm_7_1_frobenius_limit` (after Theorem 7.1): in a normed field of characteristic p, for q = p^e with e ≥ 1, if ζ^q = ζ and ‖u − ζ‖ < 1 then u^{q^h} → ζ.
- `sec7_3_directed_primes` (§7.3; for (8) and (15) only their stabilization step): in a commutative ring of finite Krull dimension, a downward-directed nonempty family of prime ideals has a least member, so one formal image contains every other one.
- `lemma_7_2_projector` (proof of Lemma 7.2): over a field of characteristic p, the operator ∏_i (1 − (Z_i ∂_i)^{p−1}) on k[[Z_1, …, Z_d]] removes exactly the monomials having some exponent prime to p, and it preserves every ideal preserved by all partial derivatives.
- `lemma_7_2_ideal_eq_bot` (proof of Lemma 7.2): over a perfect field of characteristic p, a proper radical ideal of k[[Z]] (finitely many variables) preserved by every partial derivative is zero.
- `lemma_7_2_tangent` (proof of Lemma 7.2, smoothness from the group law): over a perfect field of characteristic p, let I ⊆ k[[Z]] be proper and radical with every element of zero linear part, and let μ : k[[Z]] → k[[X]][[Y]] be a k-algebra map (pullback along the formal group law) satisfying both identity laws and carrying I into the ideal generated by I in the X variables and I in the Y variables. Then I = 0. Associativity and commutativity are not used.

Section 8 (the compact locus and the conclusion):

- `sec8_companion` (proof of Proposition 8.1): for P(T) = T^l + Σ_{i<l} c_i T^i with integer c_i, the integer matrix of Φ(z_0, …, z_{l−1}) = (z_1, …, z_{l−1}, −Σ [c_i] z_i) has determinant (−1)^l c_0 and P(Φ) = 0.
- `sec8_companion_shift`: for an additive map Ψ and an additive endomorphism F with P(F) = 0, applying the matrix of Φ to (Ψ(d), Ψ(F d), …, Ψ(F^{l−1} d)) gives (Ψ(F d), …, Ψ(F^l d)).
- `sec8_1_tensor_independence` (§8.1, the locus of (u_n, v_n) is Z × Y): for vector spaces A and B over a normed field K, with evaluations x_n on A and y_n on B along a filter, if every nonzero finite family in A has a limit in projective space along x_n, and every y_n(b) is bounded and tends to zero only for b = 0, then a tensor in A ⊗ B whose evaluation vanishes on a large set is zero.
- `sec8_1_limit_relation` (§8.1, a single relation): for bounded values g_i(n) whose metric limits are linearly independent and coefficients f_i(n) with a limit in projective space, Σ_i f_i(n) g_i(n) = 0 cannot hold on a large set.

## Not formalized

Theorems A and B as stated; the reduction of Theorem A to Theorem B (§3.1); the formal group isomorphism (2); the division, depth and ℤ_p-action facts of §3.2, which are hypotheses of `sec3_2_division_hull`; the fact that the Frobenius polynomial kills Frobenius; the tower comparison (4) and the map λ of (5); the loci and the metric limit field of §4.1; Proposition 5.1 apart from its algebraic steps; Lemma 6.1, Proposition 6.2, and Lemma 6.3 and Proposition 6.4 apart from their algebraic steps; Theorem 7.1 apart from the Frobenius limit; the topological bases, the expansion (14) and the uniform gap of §7.2; Lemma 7.2 apart from its smoothness argument (the coordinate elimination and the formal quotient with a section); Proposition 8.1 apart from its algebraic steps; and the final assembly X = closure(Z + Y). [CLAIM_MAP.tsv](CLAIM_MAP.tsv) names, for each, what is outside the formalization.

## Where Lean takes another route

- `lemma_7_2_tangent` derives the stability of the ideal under every partial derivative from the coefficients of the group law, using a recursion on coefficients for the uniqueness of derivations instead of the continuity argument of the paper.
- `sec5_1_last_index` and `sec8_1_limit_relation` are stated along an arbitrary filter; the paper uses an ultrafilter.
- `sec3_2_division_hull` removes the prime-to-p part of m with the p-adic unit factorisation m = v · p^a in ℤ_p.

## How this release was checked

On a fresh copy of this repository, the command in [README.md](README.md) built every proof from an empty build directory with Lean 4.35.0 and Mathlib v4.35.0 and reproduced [AUDIT.md](AUDIT.md). The declarations of all modules were then exported and checked again by seven checker runs: Lean's `leanchecker` in its default and its paranoid mode, Lean4Lean, NanoDa twice (the build bundled with the comparison tools and the standalone NanoDa 0.4.32; two runs of one implementation), con-leche and con-ron. All seven checker runs passed. `lake comparator` passed in its standard mode and in its paranoid mode, both with the standalone NanoDa 0.4.32 as in [comparator/README.md](../comparator/README.md).

## Comparing the statements

The folder [comparator](../comparator) holds `Challenge.lean`, which states the 22 theorems of `FullML/Paper/Statements.lean` with their proofs left open, and `comparator.json`, which lists them and permits only the axioms `propext`, `Classical.choice` and `Quot.sound`. `lake comparator` checks that each listed theorem is proved in the library with exactly the challenge's statement and only those axioms. [comparator/README.md](../comparator/README.md) gives the commands.
