-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.RingTheory.MvPowerSeries.Derivative
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Algebra.Module.LinearMap.End

/-!
# Definitions

Shared definitions for the Lean statements of the paper
*The full Mordell–Lang conjecture in positive characteristic*.

* `euler i` is the operator `Z_i ∂_i` on `k[[Z]]`, where `∂_i` is Mathlib's partial derivative
  `MvPowerSeries.pderiv i`.
* `projector p d` is the operator `∏_{i=1}^d (1 - (Z_i ∂_i)^{p-1})` of the proof of Lemma 7.2 on
  `k[[Z_1, …, Z_d]]` (the factors are taken in the order `i = 0, 1, …, d - 1`; they commute).
* `companionD b` is the integer matrix of the endomorphism
  `Φ(z_0, …, z_{l-1}) = (z_1, …, z_{l-1}, -∑_{i<l} [c_i] z_i)` of `E^l` in §8, for `l = n + 1`
  and `c = b`.
-/

@[expose] public section

namespace FullML

/-- The operator `Z_i ∂_i` on `k[[Z]]` (§7.3, proof of Lemma 7.2). -/
noncomputable def euler {k σ : Type*} [CommRing k] (i : σ) :
    Module.End k (MvPowerSeries σ k) :=
  LinearMap.mulLeft k (MvPowerSeries.X i) ∘ₗ (MvPowerSeries.pderiv i).toLinearMap

/-- The operator `∏_{i=1}^d (1 - (Z_i ∂_i)^{p-1})` on `k[[Z_1, …, Z_d]]` (§7.3, proof of
Lemma 7.2). -/
noncomputable def projector {k : Type*} [CommRing k] (p d : ℕ) :
    Module.End k (MvPowerSeries (Fin d) k) :=
  (List.ofFn fun i : Fin d => (1 - euler i ^ (p - 1) : Module.End k (MvPowerSeries (Fin d) k))).prod

/-- The integer matrix of `Φ(z_0, …, z_{l-1}) = (z_1, …, z_{l-1}, -∑_{i<l} [b_i] z_i)` (§8)
for `l = n + 1`: row `i < n` is the unit row `e_{i+1}`, and the last row is `-b`. -/
def companionD {n : ℕ} (b : Fin (n + 1) → ℤ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
  fun i j => if (i : ℕ) < n then (if (j : ℕ) = (i : ℕ) + 1 then 1 else 0) else -b j

end FullML
