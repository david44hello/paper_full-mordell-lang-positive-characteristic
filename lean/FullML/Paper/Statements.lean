-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import FullML.Defs
public import FullML.Proofs.Companion
public import FullML.Proofs.Bezout
public import FullML.Proofs.Small
public import FullML.Proofs.Projector
public import FullML.Proofs.Limit
public import FullML.Proofs.Tower
public import FullML.Proofs.Groups
public import FullML.Proofs.Scales
public import FullML.Proofs.Index
public import FullML.Proofs.Smooth
public import FullML.Proofs.Independence
public import FullML.Proofs.Tangent
public import FullML.Proofs.Batch2
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.Order.Filter.IsBounded
public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.RingTheory.Valuation.Basic
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.FieldTheory.Perfect
public import Mathlib.RingTheory.MvPowerSeries.Derivative
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.Topology.Algebra.Ring.Basic
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Order.Filter.Basic

/-!
# Statements

One theorem per formalized claim of the paper
*The full Mordell–Lang conjecture in positive characteristic*.
Each docstring names the section of the paper. Theorems A and B, Lemmas 2.1, 2.2 and 6.1,
Propositions 5.1, 6.2, 6.4 and 8.1 and Theorem 7.1 concern semiabelian varieties, formal groups,
their points over valued fields and algebraic loci, which are beyond Lean's library;
`CLAIM_MAP.tsv` records what is outside the formalization. The algebraic steps of their proofs
are stated here in the generality in which the paper uses them.
-/

@[expose] public section

open Polynomial Filter Topology

namespace FullML

/-! ## §2 Two criteria for specialness -/

/-- §2, proof of Lemma 2.1 (dense torsion). If a connected reduced subgroup of torus rank
`t' ≤ t` and abelian dimension `g' ≤ g` contains all points of order dividing `ℓ^m` for every `m`,
up to a fixed finite component group (a bounded factor `c`), then the count
`ℓ^{m(t+2g)} ≤ c ℓ^{m(t'+2g')}` for all `m` forces `t' = t` and `g' = g`. -/
theorem lemma_2_1_torsion_count (ℓ t g t' g' c : ℕ) (hℓ : 2 ≤ ℓ) (ht : t' ≤ t) (hg : g' ≤ g)
    (hcount : ∀ m : ℕ, ℓ ^ (m * (t + 2 * g)) ≤ c * ℓ ^ (m * (t' + 2 * g'))) :
    t' = t ∧ g' = g :=
  lemma_2_1_torsion_count_proof ℓ t g t' g' c hℓ ht hg hcount

/-- §2, proof of Lemma 2.2 (Bézout step). Let `φ` be an additive endomorphism of an abelian group
`M` (the induced action on the image of the weight-zero factor) with `P(φ) = 0` for an integral
polynomial `P` having no root of unity among its complex roots, and with `φ^m = 1` for some
`m > 0`. Then a nonzero integer annihilates `M`. -/
theorem lemma_2_2_annihilator {M : Type*} [AddCommGroup M] (φ : AddMonoid.End M) (P : ℤ[X])
    (hP : ∀ z : ℂ, aeval z P = 0 → ∀ m : ℕ, 0 < m → z ^ m ≠ 1)
    (hPφ : aeval φ P = 0) (m : ℕ) (hm : 0 < m) (hφm : φ ^ m = 1) :
    ∃ N : ℤ, N ≠ 0 ∧ ∀ x : M, N • x = 0 :=
  lemma_2_2_annihilator_proof φ P hP hPφ m hm hφm

/-! ## §3.2 Division and compact modules -/

/-- §3.2, the Frobenius polynomial. If `P₁ ∈ ℤ[T]` (the Weil polynomial of the abelian quotient)
is monic with every complex root of absolute value `√q`, `q ≥ 2`, and `d ≥ 1`, then
`P = P₁ · (T^d - q^d)` is monic, has nonzero constant coefficient and has no root of unity among
its complex roots. That `P` kills Frobenius is not formalized. -/
theorem sec3_2_frobenius_polynomial (q d : ℕ) (hq : 2 ≤ q) (hd : 1 ≤ d) (P₁ : ℤ[X])
    (hP₁ : P₁.Monic) (hroots : ∀ z : ℂ, aeval z P₁ = 0 → ‖z‖ ^ 2 = q) :
    (P₁ * (X ^ d - C ((q : ℤ) ^ d))).Monic ∧ (P₁ * (X ^ d - C ((q : ℤ) ^ d))).coeff 0 ≠ 0 ∧
      ∀ ζ : ℂ, (∃ r : ℕ, 0 < r ∧ ζ ^ r = 1) → aeval ζ (P₁ * (X ^ d - C ((q : ℤ) ^ d))) ≠ 0 :=
  sec3_2_frobenius_polynomial_proof q d hq hd P₁ hP₁ hroots

/-- §3.2, display (3): `V_M = ⋃_{r ≥ 0} F^{-r} M` contains the whole division hull of `M`.
Here `U` is a `ℤ_p`-module on which multiplication by `p` is injective, `F` is a `ℤ_p`-linear
endomorphism and `M` a submodule with `F^r M ⊆ p^a M` for large `r` given `a` (the shrinking of the
`F^r M`). If `[m] x ∈ M` for an integer `m ≠ 0`, then `F^r x ∈ M` for some `r ≥ 0`. -/
theorem sec3_2_division_hull {p : ℕ} [Fact p.Prime] {U : Type*} [AddCommGroup U]
    [Module ℤ_[p] U] (F : Module.End ℤ_[p] U) (M : Submodule ℤ_[p] U)
    (htf : ∀ x : U, (p : ℤ_[p]) • x = 0 → x = 0)
    (hshrink : ∀ a : ℕ, ∃ r : ℕ, ∀ x ∈ M, ∃ y ∈ M, (F ^ r) x = ((p : ℤ_[p]) ^ a) • y)
    (x : U) (m : ℤ) (hm : m ≠ 0) (hx : (m : ℤ_[p]) • x ∈ M) :
    ∃ r : ℕ, (F ^ r) x ∈ M :=
  sec3_2_division_hull_proof F M htf hshrink x m hm hx

/-! ## §5 Separation at the boundary -/

/-- §5.1, scales. Let `F` be an automorphism of an abelian group `U` and `M` a subgroup with
`F M ⊆ M` and `⋂_{r ≥ 0} F^r M = 0` (the `F^r M` shrink to zero). Every nonzero `x` of
`V_M = ⋃_{r ≥ 0} F^{-r} M` has a unique expression `x = F^h w` with `h ∈ ℤ` and `w ∈ M \ F M`.
Powers of `F`, also negative ones, are taken in the permutation group of `U`. -/
theorem sec5_1_scale_decomposition {U : Type*} [AddCommGroup U] (F : U ≃+ U)
    (M : AddSubgroup U) (hFM : ∀ y ∈ M, F y ∈ M)
    (hsep : ∀ x : U, (∀ r : ℕ, ∃ y ∈ M, (F.toEquiv ^ r) y = x) → x = 0)
    (x : U) (hx0 : x ≠ 0) (hxV : ∃ r : ℕ, (F.toEquiv ^ r) x ∈ M) :
    ∃! hw : ℤ × U, hw.2 ∈ M ∧ (∀ y ∈ M, F y ≠ hw.2) ∧ (F.toEquiv ^ hw.1) hw.2 = x :=
  sec5_1_scale_decomposition_proof F M hFM hsep x hx0 hxV

/-- §5.1, comparison at the last differing index (used for (7), in §5.4 and in §7.2). Let
`s_{0,n}, …, s_{r-1,n} > 0` be separated scales along a filter: `s_{i,n} / s_{i+1,n} → 0`. If two
coefficient lists `c, c'` agree after the index `j` and `c'_j < c_j`, then eventually
`∑_i c'_i s_{i,n} < ∑_i c_i s_{i,n}`. -/
theorem sec5_1_last_index {ι : Type*} (l : Filter ι) {r : ℕ} (s : Fin r → ι → ℝ)
    (hpos : ∀ i n, 0 < s i n)
    (hsep : ∀ i i' : Fin r, (i : ℕ) + 1 = i' → Tendsto (fun n => s i n / s i' n) l (𝓝 0))
    (c c' : Fin r → ℝ) (j : Fin r) (hj : c' j < c j) (hlast : ∀ i, j < i → c i = c' i) :
    ∀ᶠ n in l, ∑ i, c' i * s i n < ∑ i, c i * s i n :=
  sec5_1_last_index_proof l s hpos (fun i h => hsep ⟨i, by omega⟩ ⟨i + 1, h⟩ rfl) c c' j hj hlast

/-- §5.1 and §7.1: a basis adapted to the valuation. Let `v` be a valuation on a field `K` and `k`
a subfield of constants of trivial valuation that is the whole residue field: every `u` with
`v u = 1` differs from a constant by an element of smaller valuation. Then every
finite-dimensional `k`-subspace of `K` has a basis whose elements have pairwise distinct
valuations. -/
theorem sec5_1_adapted_basis {k K Γ₀ : Type*} [Field k] [Field K] [Algebra k K]
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀)
    (htriv : ∀ r : k, r ≠ 0 → v (algebraMap k K r) = 1)
    (hres : ∀ u : K, v u = 1 → ∃ r : k, v (u - algebraMap k K r) < 1)
    (V : Submodule k K) [FiniteDimensional k V] :
    ∃ (n : ℕ) (bas : Module.Basis (Fin n) k V), ∀ i j, i ≠ j → v (bas i : K) ≠ v (bas j : K) :=
  sec5_1_adapted_basis_proof v htriv hres V

/-! ## §6 From the metric limit to exact membership -/

/-- §6.2, proof of Lemma 6.3, the counting step. Let a group `Γ` (the absolute Galois group of
`k̄(A)`) act on a set, with a subgroup `Δ` (the restriction to the extension `M`) of index at most
`D`. If the `Γ`-orbit of a point has as many elements as a finite abelian group `A` (the kernel
`A[p^i](k̄)`, acting simply transitively) and the `Δ`-orbit has at most as many elements as a
subgroup `I` of it, then `[A : I] ≤ D`. -/
theorem lemma_6_3_index_bound {Γ X A : Type*} [Group Γ] [MulAction Γ X] [AddCommGroup A]
    [Finite A] (Δ : Subgroup Γ) (D : ℕ) (hΔ : Δ.index ≠ 0) (hD : Δ.index ≤ D) (x : X)
    (I : AddSubgroup A) (hΓx : Nat.card (MulAction.orbit Γ x) = Nat.card A)
    (hΔx : Nat.card (MulAction.orbit Δ x) ≤ Nat.card I) :
    I.index ≤ D :=
  lemma_6_3_index_bound_proof Δ D hΔ hD x I hΓx hΔx

/-- §6.2, end of the proof of Lemma 6.3. Let `A` be an abelian group killed by `p^i` (the points
`A[p^i](k̄)`) and `I` a subgroup of index at most `D`. If `p^c ≥ D` then `[p^c] A ⊆ I`. -/
theorem lemma_6_3_exponent {A : Type*} [AddCommGroup A] (p : ℕ) [Fact p.Prime] (i : ℕ)
    (hA : ∀ x : A, p ^ i • x = 0) (I : AddSubgroup A) (D c : ℕ) (hI0 : I.index ≠ 0)
    (hI : I.index ≤ D) (hc : D ≤ p ^ c) :
    ∀ x : A, p ^ c • x ∈ I :=
  lemma_6_3_exponent_proof p i hA I D c hI0 hI hc

/-- §6.3, proof of Proposition 6.4, display (12), on geometric points. Let `A` be an abelian
group on which multiplication by `p` is surjective (the points `A(k̄)`), and let `Y_i ⊆ A` satisfy
`[p] Y_{i+1} = Y_i` and the uniform bound (11): `Y_i + [p^c] u ⊆ Y_i` for every `u` killed by
`p^i`. Then `Y_i = ([p^{i-c}])^{-1}(Y_c)` for every `i ≥ c`. -/
theorem prop_6_4_eq12 {A : Type*} [AddCommGroup A] (p c : ℕ)
    (hdiv : ∀ y : A, ∃ x : A, p • x = y) (Y : ℕ → Set A)
    (hY : ∀ i, (fun x : A => p • x) '' Y (i + 1) = Y i)
    (h11 : ∀ i, ∀ u : A, p ^ i • u = 0 → ∀ y ∈ Y i, p ^ c • u + y ∈ Y i) :
    ∀ i, c ≤ i → Y i = (fun x : A => p ^ (i - c) • x) ⁻¹' Y c :=
  prop_6_4_eq12_proof p c hdiv Y hY h11

/-- §6.3, proof of Proposition 6.4: `p^c T_p A` is the kernel of the projection to level `c`.
Elements of `T_p A = lim_i A[p^i]` are sequences `u` with `[p] u_{i+1} = u_i` and `u_0 = 0`.
Such a `u` has `u_c = 0` if and only if `u = [p^c] v` for some `v` of the same kind. -/
theorem prop_6_4_tate_kernel {A : Type*} [AddCommGroup A] (p c : ℕ) (u : ℕ → A)
    (hu : ∀ i, p • u (i + 1) = u i) (hu0 : u 0 = 0) :
    u c = 0 ↔ ∃ v : ℕ → A, (∀ i, p • v (i + 1) = v i) ∧ v 0 = 0 ∧ ∀ i, p ^ c • v i = u i :=
  prop_6_4_tate_kernel_proof p c u hu hu0

/-- §6.3, proof of Proposition 6.4: making an actual torsion point. If `[N] x` lies in a subgroup
`S` on which multiplication by `N` is surjective (the points of `S_Z`), then `x - s` is killed by
`N` for some `s ∈ S`. -/
theorem prop_6_4_torsion_adjust {G : Type*} [AddCommGroup G] (S : AddSubgroup G) (N : ℕ)
    (hS : ∀ s ∈ S, ∃ s' ∈ S, N • s' = s) (x : G) (hx : N • x ∈ S) :
    ∃ s ∈ S, N • (x - s) = 0 :=
  prop_6_4_torsion_adjust_proof S N hS x hx

/-! ## §7 Separation on compact modules -/

/-- §7.1, the graded pieces of the valuation filtration. If the residue field is the field of
constants `k` (every `u` with `v u = 1` differs from a constant by an element of smaller
valuation), then two elements of the same nonzero valuation agree, up to a constant factor, modulo
an element of smaller valuation: each graded piece has dimension at most one over `k`. -/
theorem sec7_1_graded_piece {k K Γ₀ : Type*} [Field k] [Field K] [Algebra k K]
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀)
    (hres : ∀ u : K, v u = 1 → ∃ r : k, v (u - algebraMap k K r) < 1)
    (a b : K) (hb : b ≠ 0) (hab : v a = v b) :
    ∃ r : k, v (a - algebraMap k K r * b) < v b :=
  sec7_1_graded_piece_proof v hres a b hb hab

/-- §7.1, Theorem 7.1 (the projective limit): in characteristic `p`, for `q = p^e` with `e ≥ 1`
and a constant `ζ` with `ζ^q = ζ` (a residue in `k = 𝔽_q`), every `u` with `‖u - ζ‖ < 1` has
`u^{q^h} → ζ` as `h → ∞`. -/
theorem thm_7_1_frobenius_limit {K : Type*} [NormedField K] (p e : ℕ) [Fact p.Prime] [CharP K p]
    (he : 0 < e) (ζ u : K) (hζ : ζ ^ (p ^ e) = ζ) (hu : ‖u - ζ‖ < 1) :
    Tendsto (fun h : ℕ => u ^ ((p ^ e) ^ h)) atTop (𝓝 ζ) :=
  thm_7_1_frobenius_limit_proof p e he ζ u hζ hu

/-- §7.3, the formal subgroup generated by formal loci: in a ring of finite Krull dimension (the
complete local ring `k[[X_1, …, X_g]]`), a family of prime ideals (the kernels of the formal images
of the finite signed sums) that is directed downwards has a least member. Equivalently one formal
image contains every other one. The same argument gives (8) in §5.2 and (15) in §7.4. -/
theorem sec7_3_directed_primes {R ι : Type*} [CommRing R] [FiniteRingKrullDim R] [Nonempty ι]
    (P : ι → Ideal R) (hP : ∀ i, (P i).IsPrime)
    (hdir : ∀ i j, ∃ m, P m ≤ P i ∧ P m ≤ P j) :
    ∃ i, ∀ j, P i ≤ P j :=
  sec7_3_directed_primes_proof P hP hdir

/-- §7.3, proof of Lemma 7.2 (smoothness). Over a perfect field `k` of characteristic `p`, a proper
radical ideal of `k[[Z_1, …, Z_d]]` preserved by every partial derivative is zero. -/
theorem lemma_7_2_ideal_eq_bot {k σ : Type*} [Field k] [Finite σ] (p : ℕ) [Fact p.Prime]
    [CharP k p] [PerfectRing k p] (I : Ideal (MvPowerSeries σ k)) (hne : I ≠ ⊤)
    (hrad : I.IsRadical) (hder : ∀ i : σ, ∀ f ∈ I, MvPowerSeries.pderiv i f ∈ I) :
    I = ⊥ :=
  lemma_7_2_ideal_eq_bot_proof p I hne hrad hder

/-- §7.3, proof of Lemma 7.2, the operator `∏_{i=1}^d (1 - (Z_i ∂_i)^{p-1})` in characteristic
`p`: it removes exactly the monomials having some exponent prime to `p`, and it preserves every
ideal preserved by all partial derivatives. -/
theorem lemma_7_2_projector {k : Type*} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] (d : ℕ) :
    (∀ (f : MvPowerSeries (Fin d) k) (e : Fin d →₀ ℕ),
      MvPowerSeries.coeff e (projector p d f) =
        if ∀ i, p ∣ e i then MvPowerSeries.coeff e f else 0) ∧
    ∀ I : Ideal (MvPowerSeries (Fin d) k),
      (∀ i : Fin d, ∀ f ∈ I, MvPowerSeries.pderiv i f ∈ I) → ∀ f ∈ I, projector p d f ∈ I :=
  lemma_7_2_projector_proof p d

/-- §7.3, proof of Lemma 7.2 (smoothness from the group law). Let `I ⊆ k[[Z]]` be the ideal of the
reduced formal subgroup in the presentation with no linear terms: proper, radical, with every
element of zero linear part. Let `μ : k[[Z]] → k[[X]][[Y]]` pull functions back along the formal
group law, with the two identity laws (`Y = 0` and `X = 0` give back `f`), and let `μ` carry `I`
into the ideal generated by `I` in the `X` variables and `I` in the `Y` variables (the subgroup is
closed under the law). Over a perfect field of characteristic `p`, then `I = 0`. -/
theorem lemma_7_2_tangent {k σ : Type*} [Field k] [Finite σ] (p : ℕ)
    [Fact p.Prime] [CharP k p] [PerfectRing k p]
    (I : Ideal (MvPowerSeries σ k)) (hne : I ≠ ⊤) (hrad : I.IsRadical)
    (hlin : ∀ i : σ, ∀ f ∈ I, MvPowerSeries.coeff (Finsupp.single i 1) f = 0)
    (μ : MvPowerSeries σ k →ₐ[k] MvPowerSeries σ (MvPowerSeries σ k))
    (hleft : ∀ f, MvPowerSeries.constantCoeff (μ f) = f)
    (hright : ∀ f, MvPowerSeries.map MvPowerSeries.constantCoeff (μ f) = f)
    (hclosed : ∀ f ∈ I, μ f ∈ I.map MvPowerSeries.C ⊔ I.map (MvPowerSeries.map MvPowerSeries.C)) :
    I = ⊥ :=
  lemma_7_2_tangent_proof p I hne hrad hlin μ hleft hright hclosed

/-! ## §8 The compact locus -/

/-- §8, proof of Proposition 8.1: the isogeny `Φ`. For `P(T) = T^l + ∑_{i<l} c_i T^i`
(`l = n + 1`, `c_i` integers), the integer matrix of
`Φ(z_0, …, z_{l-1}) = (z_1, …, z_{l-1}, -∑ [c_i] z_i)` has determinant `(-1)^l c_0` and
satisfies `P(Φ) = 0`. -/
theorem sec8_companion {n : ℕ} (b : Fin (n + 1) → ℤ) :
    (companionD b).det = (-1) ^ (n + 1) * b 0 ∧
      aeval (companionD b) (X ^ (n + 1) + ∑ i : Fin (n + 1), C (b i) * X ^ (i : ℕ)) = 0 :=
  sec8_companion_proof b

/-- §8, proof of Proposition 8.1: `Φ` replaces `d` by `F d` in the tuple
`(Ψ(d), Ψ(F d), …, Ψ(F^{l-1} d))`, by additivity of `Ψ`, when `P(F) = 0`. -/
theorem sec8_companion_shift {M E : Type*} [AddCommGroup M] [AddCommGroup E] {n : ℕ}
    (b : Fin (n + 1) → ℤ) (F : AddMonoid.End M)
    (hF : aeval F (X ^ (n + 1) + ∑ i : Fin (n + 1), C (b i) * X ^ (i : ℕ)) = 0)
    (Ψ : M →+ E) (d : M) :
    (fun i => ∑ j, companionD b i j • Ψ ((F ^ (j : ℕ)) d)) =
      fun i : Fin (n + 1) => Ψ ((F ^ (i : ℕ)) (F d)) :=
  sec8_companion_shift_proof b F hF Ψ d

/-- §8.1, proof of Theorem B, passing a relation to the metric limit. Along a filter (the
ultrafilter), let the values `g_i(n) = g_i(u_n)` be bounded and have `C`-linearly independent
metric limits: a combination `∑_i c_i g_i(n)` tends to zero only if every `c_i = 0` (the `g_i` are
independent on `Z` and the metric limit is the generic point (9)). Let the coefficients
`f_i(n) = f_i(v_n)` have a limit in projective space (Proposition 8.1): some rescaling
`s_n f_i(n)` converges to `c_i` with `c ≠ 0`. Then `∑_i f_i(n) g_i(n) = 0` cannot hold on a large
set. -/
theorem sec8_1_limit_relation {ι C : Type*} [NormedField C] (l : Filter ι) {r : ℕ}
    (f g : Fin r → ι → C) (hbdd : ∃ B : ℝ, ∀ᶠ n in l, ∀ i, ‖g i n‖ ≤ B)
    (hgen : ∀ c : Fin r → C, Tendsto (fun n => ∑ i, c i * g i n) l (𝓝 0) → ∀ i, c i = 0)
    (s : ι → C) (c : Fin r → C) (hc : c ≠ 0)
    (hlim : ∀ i, Tendsto (fun n => s n * f i n) l (𝓝 (c i))) :
    ¬ ∀ᶠ n in l, ∑ i, f i n * g i n = 0 :=
  sec8_1_limit_relation_proof l f g hbdd hgen s c hc hlim

/-- §8.1, proof of Theorem B: the algebraic locus of the pair `(u_n, v_n)` is all of `Z × Y`.
`A` stands for the regular functions on the affine piece of `Y` and `B` for those on the affine
piece of `Z`; `x n` and `y n` are evaluation at `v_n ∈ Y` and at `u_n ∈ Z` (exact membership on a
large set). The inputs: every nonzero finite family in `A` has a limit in projective space along
`v_n` (Proposition 8.1 and the definition of `Y`); the values `y n b` are bounded and tend to zero
only for `b = 0` (the metric limit of `u_n` is the generic point (9) of `Z`). Then a function
`t ∈ A ⊗ B` on the product that vanishes at `(v_n, u_n)` on a large set is zero. -/
theorem sec8_1_tensor_independence {K A B α : Type*} [NormedField K]
    [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
    (l : Filter α) (x : α → A →ₗ[K] K) (y : α → B →ₗ[K] K)
    (projective : ∀ (r : ℕ) (f : Fin r → A), f ≠ 0 →
      ∃ (s : α → K) (c : Fin r → K), c ≠ 0 ∧
        ∀ i, Tendsto (fun n => s n * x n (f i)) l (𝓝 (c i)))
    (bounded : ∀ b, IsBoundedUnder (· ≤ ·) l (fun n => ‖y n b‖))
    (generic : ∀ b, Tendsto (fun n => y n b) l (𝓝 0) → b = 0)
    (t : TensorProduct K A B)
    (rel : ∀ᶠ n in l, TensorProduct.lift ((LinearMap.mul K K).compl₁₂ (x n) (y n)) t = 0) :
    t = 0 :=
  sec8_1_tensor_independence_proof l x y projective bounded generic t rel

end FullML
