-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import FullML.Defs
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Normed.Ring.Lemmas

/-! The projective normalization argument for independence in §8.1.
A metric limit vanishes when the representing sequence tends to zero.
No convergence of the individual boundary coordinates is required. -/

open Filter
open scoped Topology

namespace FullML

/-- Multiplication by a bounded boundary coordinate preserves the error
in replacing each normalized coefficient by its limit. -/
public theorem normalized_relation_limit {K α ι : Type*} [NormedField K] [Fintype ι]
    (l : Filter α) (f g : ι → α → K) (s : α → K) (c : ι → K)
    (bounded : ∀ i, IsBoundedUnder (· ≤ ·) l (norm ∘ g i))
    (lim : ∀ i, Tendsto (fun n => s n * f i n) l (𝓝 (c i)))
    (rel : ∀ᶠ n in l, ∑ i, f i n * g i n = 0) :
    Tendsto (fun n => ∑ i, c i * g i n) l (𝓝 0) := by
  have term (i : ι) :
      Tendsto (fun n => (c i - s n * f i n) * g i n) l (𝓝 0) := by
    apply Tendsto.zero_mul_isBoundedUnder_le _ (bounded i)
    simpa only [sub_self] using (tendsto_const_nhds (x := c i) (f := l)).sub (lim i)
  have hs := tendsto_finsetSum Finset.univ (fun i _ => term i)
  simp only [Finset.sum_const_zero] at hs
  apply hs.congr'
  filter_upwards [rel] with n hn
  simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum, hn, mul_zero, sub_zero]

/-- A nonzero projective limit of the coefficient vector contradicts
independence of the bounded coordinates modulo null sequences. -/
public theorem no_projective_relation {K α ι : Type*} [NormedField K] [Fintype ι]
    (l : Filter α) (f g : ι → α → K) (s : α → K) (c : ι → K)
    (bounded : ∀ i, IsBoundedUnder (· ≤ ·) l (norm ∘ g i))
    (indep : ∀ a : ι → K, Tendsto (fun n => ∑ i, a i * g i n) l (𝓝 0) → ∀ i, a i = 0)
    (lim : ∀ i, Tendsto (fun n => s n * f i n) l (𝓝 (c i))) (nonzero : c ≠ 0) :
    ¬ ∀ᶠ n in l, ∑ i, f i n * g i n = 0 := by
  intro rel
  exact nonzero (funext (indep c (normalized_relation_limit l f g s c bounded lim rel)))

public theorem sec8_1_limit_relation_proof {ι C : Type*} [NormedField C] (l : Filter ι) {r : ℕ}
    (f g : Fin r → ι → C) (hbdd : ∃ B : ℝ, ∀ᶠ n in l, ∀ i, ‖g i n‖ ≤ B)
    (hgen : ∀ c : Fin r → C, Tendsto (fun n => ∑ i, c i * g i n) l (𝓝 0) → ∀ i, c i = 0)
    (s : ι → C) (c : Fin r → C) (hc : c ≠ 0)
    (hlim : ∀ i, Tendsto (fun n => s n * f i n) l (𝓝 (c i))) :
    ¬ ∀ᶠ n in l, ∑ i, f i n * g i n = 0 := by
  obtain ⟨B, hB⟩ := hbdd
  exact no_projective_relation l f g s c (fun i => ⟨B, hB.mono fun _ h => h i⟩) hgen hlim hc

end FullML
