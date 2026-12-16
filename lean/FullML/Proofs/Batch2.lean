-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import FullML.Defs
public import Mathlib.RingTheory.Valuation.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Algebra.CharP.Frobenius

/-! Valuation bases, convergence to a residue representative, and
stabilization of directed formal images in §§5 and 7. -/

open Filter Topology

namespace FullML

/-- Cancel the leading residue after dividing by the second element. -/
public theorem sec7_1_graded_piece_proof {k K Γ₀ : Type*} [Field k] [Field K] [Algebra k K]
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀)
    (hres : ∀ u : K, v u = 1 → ∃ r : k, v (u - algebraMap k K r) < 1)
    (a b : K) (hb : b ≠ 0) (hab : v a = v b) :
    ∃ r : k, v (a - algebraMap k K r * b) < v b := by
  have hu : v (a / b) = 1 := by
    rw [v.map_div, hab, div_self (v.ne_zero_iff.mpr hb)]
  obtain ⟨r, hr⟩ := hres _ hu
  refine ⟨r, ?_⟩
  have h := mul_lt_of_lt_one_left (v.pos_iff.mpr hb) hr
  rwa [← map_mul, sub_mul, div_mul_cancel₀ _ hb] at h

/-- A vector outside the span can always be chosen with a new valuation.
Otherwise the finite set of old values attained outside the span has a least
element. Cancelling its leading residue produces a smaller one. -/
private theorem new_value {k K Γ₀ : Type*} [Field k] [Field K] [Algebra k K]
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀)
    (hres : ∀ u : K, v u = 1 → ∃ r : k, v (u - algebraMap k K r) < 1)
    {V : Submodule k K} {n : ℕ} (b : Fin n → V) (li : LinearIndependent k b)
    (proper : ¬ ⊤ ≤ Submodule.span k (Set.range b)) :
    ∃ x : V, x ∉ Submodule.span k (Set.range b) ∧
      v (x : K) ∉ Set.range (fun i => v (b i : K)) := by
  classical
  let W := Submodule.span k (Set.range b)
  let value (x : V) := v (x : K)
  let S := Finset.univ.filter (fun i => ∃ x : V, x ∉ W ∧ value (b i) = value x)
  by_contra! h
  have hit (x : V) (hx : x ∉ W) : ∃ i ∈ S, value (b i) = value x := by
    obtain ⟨i, hi⟩ := h x hx
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hx, hi⟩, hi⟩
  obtain ⟨x₀, _, hx₀⟩ := Set.not_subset.mp proper
  obtain ⟨j, hj, _⟩ := hit x₀ hx₀
  obtain ⟨i, hi, least⟩ := S.exists_min_image (fun i => value (b i)) ⟨j, hj⟩
  obtain ⟨x, hx, he⟩ := (Finset.mem_filter.mp hi).2
  have hb : (b i : K) ≠ 0 := fun hzero => li.ne_zero i (Subtype.ext hzero)
  obtain ⟨r, hr⟩ := sec7_1_graded_piece_proof v hres (x : K) (b i) hb he.symm
  have hnew : x - r • b i ∉ W := by
    intro hmem
    have hbi : b i ∈ W := Submodule.subset_span (Set.mem_range_self i)
    exact hx ((sub_add_cancel x (r • b i)) ▸ W.add_mem hmem (W.smul_mem r hbi))
  obtain ⟨m, hm, eqm⟩ := hit _ hnew
  have hv : value (x - r • b i) < value (b i) := by
    change v ((x : K) - r • (b i : K)) < _
    rwa [Algebra.smul_def]
  exact (not_lt_of_ge (least m hm)) (eqm.trans_lt hv)

/-- Successively enlarge the independent family, until its size is the dimension.
The residue cancellation hypothesis suffices even without triviality on constants. -/
public theorem sec5_1_adapted_basis_proof {k K Γ₀ : Type*} [Field k] [Field K] [Algebra k K]
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀)
    (_htriv : ∀ r : k, r ≠ 0 → v (algebraMap k K r) = 1)
    (hres : ∀ u : K, v u = 1 → ∃ r : k, v (u - algebraMap k K r) < 1)
    (V : Submodule k K) [FiniteDimensional k V] :
    ∃ (n : ℕ) (bas : Module.Basis (Fin n) k V), ∀ i j, i ≠ j → v (bas i : K) ≠ v (bas j : K) := by
  classical
  let value (x : V) := v (x : K)
  have build (m : ℕ) (hm : m ≤ Module.finrank k V) :
      ∃ b : Fin m → V, LinearIndependent k b ∧ Function.Injective (value ∘ b) := by
    induction m with
    | zero =>
      exact ⟨Fin.elim0, linearIndependent_empty_type, Function.injective_of_subsingleton _⟩
    | succ m ih =>
      obtain ⟨b, li, distinct⟩ := ih (by omega)
      have proper : ¬ ⊤ ≤ Submodule.span k (Set.range b) := by
        intro hspan
        have he := Module.finrank_eq_card_basis (Module.Basis.mk li hspan)
        rw [Fintype.card_fin] at he
        omega
      obtain ⟨x, hx, hnew⟩ := new_value v hres b li proper
      refine ⟨Fin.cons x b, li.finCons hx, ?_⟩
      rw [Fin.comp_cons]
      exact Fin.cons_injective_of_injective hnew distinct
  obtain ⟨b, li, distinct⟩ := build (Module.finrank k V) le_rfl
  refine ⟨_, basisOfLinearIndependentOfCardEqFinrank' b li (Fintype.card_fin _), ?_⟩
  rw [coe_basisOfLinearIndependentOfCardEqFinrank']
  exact fun _ _ hij => distinct.ne hij

/-- The Frobenius power fixes the residue representative and drives the error to zero. -/
public theorem thm_7_1_frobenius_limit_proof {K : Type*} [NormedField K] (p e : ℕ) [Fact p.Prime] [CharP K p]
    (he : 0 < e) (ζ u : K) (hζ : ζ ^ (p ^ e) = ζ) (hu : ‖u - ζ‖ < 1) :
    Tendsto (fun h : ℕ => u ^ ((p ^ e) ^ h)) atTop (𝓝 ζ) := by
  have hq : 1 < p ^ e := Nat.one_lt_pow he.ne' (Fact.out : p.Prime).one_lt
  have fixed (h : ℕ) : ζ ^ ((p ^ e) ^ h) = ζ := by
    induction h with
    | zero => simp
    | succ h ih => rw [pow_succ, pow_mul, ih, hζ]
  apply tendsto_sub_nhds_zero_iff.mp
  have h := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hu).comp
    (tendsto_pow_atTop_atTop_of_one_lt hq)
  apply h.congr'
  filter_upwards with n
  change (u - ζ) ^ ((p ^ e) ^ n) = _
  rw [← pow_mul, sub_pow_char_pow, pow_mul p e n, fixed]

/-- Minimize the finite prime height once, then use directedness for each comparison. -/
public theorem sec7_3_directed_primes_proof {R ι : Type*} [CommRing R] [FiniteRingKrullDim R] [Nonempty ι]
    (P : ι → Ideal R) (hP : ∀ i, (P i).IsPrime)
    (hdir : ∀ i j, ∃ m, P m ≤ P i ∧ P m ≤ P j) :
    ∃ i, ∀ j, P i ≤ P j := by
  classical
  have heights : ∃ n : ℕ, ∃ i, (P i).height = n := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    have := hP i
    exact ⟨(P i).height.toNat, i, (ENat.natCast_toNat (P i).height_ne_top_of_isPrime).symm⟩
  obtain ⟨i, hi⟩ := Nat.find_spec heights
  refine ⟨i, fun j => ?_⟩
  obtain ⟨m, hmi, hmj⟩ := hdir i j
  have := hP m
  have hm := ENat.natCast_toNat (P m).height_ne_top_of_isPrime
  have least := Nat.find_min' heights ⟨m, hm.symm⟩
  have hle : (P i).height ≤ (P m).height := by
    rw [hi, ← hm]
    exact_mod_cast least
  exact ((P m).eq_of_le_of_height_le hmi hle).symm.le.trans hmj

end FullML
