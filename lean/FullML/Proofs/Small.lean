-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import FullML.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Algebra.Order.Group.Nat

/-!
# Short algebraic steps

Counting torsion (§2, proof of Lemma 2.1) and the Frobenius polynomial (§3.2).
-/

@[expose] public section

open Polynomial

namespace FullML

/-- If `ℓ^{mB} ≤ c ℓ^{ma}` for every `m` and `a < B`, taking `m = c` gives
`c < 2^c ≤ ℓ^{c(B - a)} ≤ c`. -/
private theorem exponent_eq (ℓ a B c : ℕ) (hℓ : 2 ≤ ℓ) (hle : a ≤ B)
    (hcount : ∀ m : ℕ, ℓ ^ (m * B) ≤ c * ℓ ^ (m * a)) : a = B := by
  by_contra hne
  have hlt : 1 ≤ B - a := by omega
  have hsplit : ℓ ^ (c * B) = ℓ ^ (c * a) * ℓ ^ (c * (B - a)) := by
    rw [← pow_add, ← Nat.mul_add, Nat.add_sub_cancel' hle]
  have hpos : 0 < ℓ ^ (c * a) := by positivity
  have hupper : ℓ ^ (c * (B - a)) ≤ c := by
    have h := hcount c
    rw [hsplit] at h
    exact le_of_mul_le_mul_left (h.trans_eq (mul_comm _ _)) hpos
  have hlower : c < ℓ ^ (c * (B - a)) :=
    calc c < 2 ^ c := Nat.lt_two_pow_self
      _ ≤ ℓ ^ c := Nat.pow_le_pow_left hℓ c
      _ ≤ ℓ ^ (c * (B - a)) :=
        Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_right c (by omega))
  omega

theorem lemma_2_1_torsion_count_proof (ℓ t g t' g' c : ℕ) (hℓ : 2 ≤ ℓ) (ht : t' ≤ t)
    (hg : g' ≤ g) (hcount : ∀ m : ℕ, ℓ ^ (m * (t + 2 * g)) ≤ c * ℓ ^ (m * (t' + 2 * g'))) :
    t' = t ∧ g' = g := by
  have heq := exponent_eq ℓ (t' + 2 * g') (t + 2 * g) c hℓ (by omega) hcount
  omega

private theorem aeval_zero_eq (P : ℤ[X]) : aeval (0 : ℂ) P = ((P.coeff 0 : ℤ) : ℂ) := by
  simp [Polynomial.aeval_def, Polynomial.eval₂_at_zero]

theorem sec3_2_frobenius_polynomial_proof (q l : ℕ) (hq : 2 ≤ q) (hl : 1 ≤ l) (P₁ : ℤ[X])
    (hP₁ : P₁.Monic) (hroots : ∀ z : ℂ, aeval z P₁ = 0 → ‖z‖ ^ 2 = q) :
    (P₁ * (X ^ l - C ((q : ℤ) ^ l))).Monic ∧ (P₁ * (X ^ l - C ((q : ℤ) ^ l))).coeff 0 ≠ 0 ∧
      ∀ ζ : ℂ, (∃ r : ℕ, 0 < r ∧ ζ ^ r = 1) →
        aeval ζ (P₁ * (X ^ l - C ((q : ℤ) ^ l))) ≠ 0 := by
  have hq0 : (q : ℝ) ≠ 0 := by positivity
  have hq1 : (q : ℝ) ≠ 1 := by exact_mod_cast (show q ≠ 1 by omega)
  refine ⟨hP₁.mul (monic_X_pow_sub_C _ (by omega)), ?_, ?_⟩
  · rw [mul_coeff_zero]
    refine mul_ne_zero ?_ ?_
    · intro h0
      have hz := hroots 0 (by rw [aeval_zero_eq, h0]; simp)
      simp at hz
      exact hq0 hz.symm
    · rw [coeff_sub, coeff_X_pow, coeff_C_zero]
      simp only [show (0 : ℕ) ≠ l by omega, ite_false, zero_sub, neg_ne_zero]
      exact pow_ne_zero _ (by exact_mod_cast (show q ≠ 0 by omega))
  · rintro ζ ⟨r, hr, hζ⟩ hzero
    have hn : ‖ζ‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hζ (by omega)
    rw [map_mul, mul_eq_zero] at hzero
    rcases hzero with h | h
    · have := hroots ζ h
      rw [hn] at this
      exact hq1 (by simpa using this.symm)
    · have h' : ζ ^ l = ((q : ℂ)) ^ l := by
        simpa [sub_eq_zero] using h
      have hnorm := congrArg norm h'
      rw [norm_pow, norm_pow, hn, one_pow, Complex.norm_natCast] at hnorm
      have : (q : ℝ) ^ l = 1 := hnorm.symm
      rw [pow_eq_one_iff_of_nonneg (by positivity) (by omega)] at this
      exact hq1 this

end FullML
