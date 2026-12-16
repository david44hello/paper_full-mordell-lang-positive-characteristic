-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import FullML.Proofs.Smooth
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.RingTheory.MvPowerSeries.Inverse

/-! The invariant differentiation step of Lemma 7.2.  The two groups
of variables are written as an iterated power series ring. -/

open Finsupp MvPowerSeries

namespace FullML

section

variable {σ k : Type*} [Field k] [Fintype σ]

/-- Give every nonconstant monomial to one variable dividing it. -/
private theorem peel (f : MvPowerSeries σ k) :
    ∃ g : σ → MvPowerSeries σ k, C (constantCoeff f) + ∑ i, X i * g i = f := by
  classical
  have has (m : σ →₀ ℕ) (h : m ≠ 0) : ∃ i, single i 1 ≤ m := by
    obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp h
    exact ⟨i, single_le_iff.mpr (Nat.pos_of_ne_zero hi)⟩
  let pick (m : σ →₀ ℕ) : Option σ := if h : m ≠ 0 then some (has m h).choose else none
  let g (i : σ) : MvPowerSeries σ k := fun m =>
    if pick (m + single i 1) = some i then coeff (m + single i 1) f else 0
  refine ⟨g, ?_⟩
  ext m
  rw [map_add, map_sum, coeff_C]
  by_cases hm : m = 0
  · subst m
    simp [coeff_zero_eq_constantCoeff_apply]
  rw [ite_eq_right hm, zero_add]
  let j := (has m hm).choose
  have hj : single j 1 ≤ m := (has m hm).choose_spec
  have hp : pick m = some j := dite_eq_left hm
  rw [Finset.sum_eq_single j]
  · rw [X, coeff_monomial_mul, ite_eq_left hj, one_mul]
    change (if pick (m - single j 1 + single j 1) = some j then
      coeff (m - single j 1 + single j 1) f else 0) = _
    rw [tsub_add_cancel_of_le hj, ite_eq_left hp]
  · intro i _ hi
    rw [X, coeff_monomial_mul]
    split
    · next h =>
      rw [one_mul]
      change (if pick (m - single i 1 + single i 1) = some i then
        coeff (m - single i 1 + single i 1) f else 0) = _
      simp [tsub_add_cancel_of_le h, hp, Ne.symm hi]
    · rfl
  · simp

/-- Uniqueness of derivations follows coefficient by coefficient.
Multiplication by a variable reduces the degree still to be checked. -/
private theorem linear_recursion_zero (D : MvPowerSeries σ k →+ MvPowerSeries σ k)
    (hC : ∀ a, D (C a) = 0) (hX : ∀ i f, D (X i * f) = X i * D f)
    (f : MvPowerSeries σ k) : D f = 0 := by
  classical
  ext m
  rw [map_zero]
  induction m using WellFounded.induction (measure (fun d : σ →₀ ℕ => d.degree)).wf
      generalizing f with
  | h m ih =>
    obtain ⟨g, he⟩ := peel f
    rw [← he, map_add, hC, zero_add, map_sum, map_sum]
    apply Finset.sum_eq_zero
    intro i _
    rw [hX, X, coeff_monomial_mul]
    split
    · next h =>
      have hlt : (m - single i 1).degree < m.degree := by
        have ht := congrArg Finsupp.degree (tsub_add_cancel_of_le h)
        rw [map_add, degree_single] at ht
        omega
      rw [ih _ hlt, mul_zero]
    · rfl

omit [Fintype σ] in
private theorem tangent_rule {R : Type*} [CommRing R] (i : σ)
    (u v : MvPowerSeries σ R) :
    coeff (single i 1) (u * v) =
      constantCoeff u * coeff (single i 1) v + constantCoeff v * coeff (single i 1) u := by
  have linear (g : MvPowerSeries σ R) :
      constantCoeff (pderiv i g) = coeff (single i 1) g := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_pderiv]
    simp
  rw [← linear, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
    linear, linear]

variable (μ : MvPowerSeries σ k →ₐ[k] MvPowerSeries σ (MvPowerSeries σ k))

private theorem tangent_formula (hleft : ∀ f, constantCoeff (μ f) = f)
    (i : σ) (f : MvPowerSeries σ k) :
    coeff (single i 1) (μ f) =
      ∑ j, coeff (single i 1) (μ (X j)) * pderiv j f := by
  classical
  let t (g : MvPowerSeries σ k) := coeff (single i 1) (μ g)
  let D : MvPowerSeries σ k →+ MvPowerSeries σ k := {
    toFun := fun g => t g - ∑ j, t (X j) * pderiv j g
    map_zero' := by simp [t]
    map_add' := by
      intro g h
      simp only [t, map_add, mul_add, Finset.sum_add_distrib]
      exact add_sub_add_comm _ _ _ _
  }
  apply sub_eq_zero.mp
  change D f = 0
  apply linear_recursion_zero
  · intro a
    have he : μ (C a) = C (C a) := by
      rw [c_eq_algebraMap, AlgHom.commutes, MvPowerSeries.algebraMap_apply, ← c_eq_algebraMap]
    simp [D, t, he, coeff_C]
  · intro j g
    have ht : t (X j * g) = X j * t g + g * t (X j) := by
      simp only [t, map_mul, tangent_rule, hleft]
    have hterm (a : σ) :
        t (X a) * pderiv a (X j * g) =
        X j * (t (X a) * pderiv a g) + if a = j then g * t (X j) else 0 := by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_add, mul_left_comm _ (X j)]
      by_cases ha : a = j
      · subst a
        simp [pderiv_X_self, mul_comm]
      · simp [ha, pderiv_X_of_ne (Ne.symm ha)]
    change t (X j * g) - ∑ a, t (X a) * pderiv a (X j * g) =
      X j * (t g - ∑ a, t (X a) * pderiv a g)
    simp only [ht, hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      ← Finset.mul_sum, add_sub_add_right_eq_sub, mul_sub]

omit [Fintype σ] in
private theorem linear_mem (I : Ideal (MvPowerSeries σ k)) (i : σ)
    (h0 : ∀ f ∈ I, constantCoeff f = 0)
    (h1 : ∀ f ∈ I, coeff (single i 1) f = 0)
    (u : MvPowerSeries σ (MvPowerSeries σ k))
    (hu : u ∈ I.map C ⊔ I.map (MvPowerSeries.map C)) :
    coeff (single i 1) u ∈ I := by
  classical
  let J : Ideal (MvPowerSeries σ (MvPowerSeries σ k)) := {
    carrier := {g | constantCoeff g ∈ I ∧ coeff (single i 1) g ∈ I}
    zero_mem' := by simp
    add_mem' := fun {a b} ha hb => by
      change constantCoeff (a + b) ∈ I ∧ coeff (single i 1) (a + b) ∈ I
      rw [map_add, map_add]
      exact ⟨I.add_mem ha.1 hb.1, I.add_mem ha.2 hb.2⟩
    smul_mem' := fun a b hb => by
      change constantCoeff (a * b) ∈ I ∧ coeff (single i 1) (a * b) ∈ I
      rw [map_mul, tangent_rule]
      exact ⟨I.mul_mem_left _ hb.1,
        I.add_mem (I.mul_mem_left _ hb.2) (I.mul_mem_right _ hb.1)⟩
  }
  have hJ : I.map C ⊔ I.map (MvPowerSeries.map C) ≤ J := by
    apply sup_le
    · apply Ideal.map_le_iff_le_comap.mpr
      intro g hg
      change constantCoeff (C g : MvPowerSeries σ _) ∈ I ∧ coeff (single i 1) (C g) ∈ I
      simp [hg, coeff_C]
    · apply Ideal.map_le_iff_le_comap.mpr
      intro g hg
      change constantCoeff (MvPowerSeries.map C g) ∈ I ∧
        coeff (single i 1) (MvPowerSeries.map C g) ∈ I
      rw [constantCoeff_map, coeff_map, h0 g hg, h1 g hg, map_zero]
      exact ⟨I.zero_mem, I.zero_mem⟩
  exact (hJ hu).2

end

/-- Lemma 7.2 after eliminating the linear equations. In an iterated series
ring the two coordinate inclusions are the outer constant series map and
the coefficientwise inner constant series map. The multiplication law
has identity zero on both sides and respects the equations generated by
the two copies of the ideal. Under these hypotheses the equations vanish. -/
public theorem lemma_7_2_tangent_proof {k σ : Type*} [Field k] [Finite σ] (p : ℕ)
    [Fact p.Prime] [CharP k p] [PerfectRing k p]
    (I : Ideal (MvPowerSeries σ k)) (hne : I ≠ ⊤) (hrad : I.IsRadical)
    (hlin : ∀ i : σ, ∀ f ∈ I, coeff (single i 1) f = 0)
    (μ : MvPowerSeries σ k →ₐ[k] MvPowerSeries σ (MvPowerSeries σ k))
    (hleft : ∀ f, constantCoeff (μ f) = f)
    (hright : ∀ f, MvPowerSeries.map constantCoeff (μ f) = f)
    (hclosed : ∀ f ∈ I, μ f ∈ I.map C ⊔ I.map (MvPowerSeries.map C)) :
    I = ⊥ := by
  classical
  let := Fintype.ofFinite σ
  have h0 (f) (hf : f ∈ I) : constantCoeff f = 0 := by
    by_contra h
    exact hne (I.eq_top_of_isUnit_mem hf
      (isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr h)))
  let T : Matrix σ σ (MvPowerSeries σ k) :=
    fun i j => coeff (single i 1) (μ (X j))
  have hT : constantCoeff.mapMatrix T = 1 := by
    ext i j
    change constantCoeff (coeff (single i 1) (μ (X j))) = _
    rw [← coeff_map, hright, coeff_X, Matrix.one_apply]
    simp [Finsupp.single_left_inj]
  have hdet : IsUnit T.det := by
    rw [isUnit_iff_constantCoeff, RingHom.map_det, hT, Matrix.det_one]
    exact isUnit_one
  apply lemma_7_2_ideal_eq_bot_proof p I hne hrad
  intro i f hf
  let v (j : σ) := pderiv j f
  have hv (j : σ) : T.mulVec v j ∈ I := by
    rw [Matrix.mulVec, dotProduct]
    exact (tangent_formula μ hleft j f) ▸ linear_mem I j h0 (hlin j) (μ f) (hclosed f hf)
  have hinv : T⁻¹.mulVec (T.mulVec v) i ∈ I := by
    exact I.sum_mem (fun j _ => I.mul_mem_left (T⁻¹ i j) (hv j))
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec] at hinv
  exact hinv

end FullML
