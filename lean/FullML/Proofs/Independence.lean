-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import FullML.Proofs.Limit
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Algebra.Algebra.Bilinear

/-! Separation of the affine coordinate rings in §8.1. -/

open Filter TensorProduct
open scoped Topology

namespace FullML

variable {K A B α : Type*} [NormedField K]
  [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]

private theorem finite_presentation (t : A ⊗[K] B) :
    ∃ (r : ℕ) (f : Fin r → A) (g : Fin r → B),
      LinearIndependent K g ∧ (∑ i, f i ⊗ₜ[K] g i) = t := by
  classical
  let b := Module.Basis.ofVectorSpace K B
  obtain ⟨u, hu⟩ := eq_repr_basis_right b t
  let e := u.support.equivFin.symm
  refine ⟨u.support.card, fun i => u (e i), fun i => b (e i), ?_, ?_⟩
  · exact b.linearIndependent.comp (fun i => (e i).val)
      (Subtype.val_injective.comp e.injective)
  · exact (e.sum_comp (fun j => u j.val ⊗ₜ[K] b j.val)).trans
      ((Finset.sum_coe_sort u.support (fun j => u j ⊗ₜ[K] b j)).trans hu)

/-- Joint independence on affine charts. The two families of evaluations
can be linear maps on arbitrary vector spaces. For coordinate rings, the
conclusion says no nonzero function on the product vanishes on a large set.
The bounded side is generic modulo sequences tending to zero. The other
side has nondegenerate projective limits for all nonzero lists. -/
public theorem sec8_1_tensor_independence_proof
    (l : Filter α) (x : α → A →ₗ[K] K) (y : α → B →ₗ[K] K)
    (projective : ∀ (r : ℕ) (f : Fin r → A), f ≠ 0 →
      ∃ (s : α → K) (c : Fin r → K), c ≠ 0 ∧
        ∀ i, Tendsto (fun n => s n * x n (f i)) l (𝓝 (c i)))
    (bounded : ∀ b, IsBoundedUnder (· ≤ ·) l (fun n => ‖y n b‖))
    (generic : ∀ b, Tendsto (fun n => y n b) l (𝓝 0) → b = 0)
    (t : A ⊗[K] B)
    (rel : ∀ᶠ n in l, TensorProduct.lift ((LinearMap.mul K K).compl₁₂ (x n) (y n)) t = 0) :
    t = 0 := by
  classical
  obtain ⟨r, f, g, independent, rfl⟩ := finite_presentation t
  by_cases hf : f = 0
  · simp [hf]
  obtain ⟨s, c, hc, lim⟩ := projective r f hf
  have sep (a : Fin r → K)
      (h : Tendsto (fun n => ∑ i, a i * y n (g i)) l (𝓝 0)) : ∀ i, a i = 0 := by
    apply Fintype.linearIndependent_iff.mp independent a
    apply generic
    simpa only [map_sum, map_smul, smul_eq_mul] using h
  exfalso
  apply no_projective_relation l (fun i n => x n (f i)) (fun i n => y n (g i)) s c
    (fun i => bounded (g i)) sep lim hc
  filter_upwards [rel] with n hn
  simpa only [map_sum, lift.tmul, LinearMap.compl₁₂_apply] using! hn

end FullML
