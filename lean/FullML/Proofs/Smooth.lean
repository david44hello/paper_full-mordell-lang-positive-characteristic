-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import FullML.Proofs.Projector
public import Mathlib.RingTheory.MvPowerSeries.Expand
public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import Mathlib.FieldTheory.Perfect

/-! The characteristic-p argument for smoothness in Lemma 7.2. -/

open Finsupp MvPowerSeries

namespace FullML
section

variable {σ k : Type*} [Field k] {I : Ideal (MvPowerSeries σ k)}
variable (p : ℕ) [Fact p.Prime] [CharP k p]

omit [Fact p.Prime] in
private theorem factor_index {m : σ →₀ ℕ} (h : ∀ i, p ∣ m i) : ∃ d, p • d = m := by
  exact ⟨m.mapRange (fun a => a / p) (Nat.zero_div p),
    (Finsupp.ext fun i => Nat.eq_mul_of_div_eq_right (h i) rfl).symm⟩

variable [PerfectRing k p] [Finite σ]

private theorem root_in_ideal
    (rad : I.IsRadical)
    (stable : ∀ (i : σ) (f : MvPowerSeries σ k), f ∈ I → pderiv i f ∈ I)
    {f : MvPowerSeries σ k} (hf : f ∈ I) :
    ∃ r ∈ I, ∀ d : σ →₀ ℕ, (coeff d r) ^ p = coeff (p • d) f := by
  classical
  let := Fintype.ofFinite σ
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  let r : MvPowerSeries σ k := fun d => (frobeniusEquiv k p).symm (coeff (p • d) f)
  have hc (d : σ →₀ ℕ) : (coeff d r) ^ p = coeff (p • d) f :=
    (frobeniusEquiv k p).apply_symm_apply _
  refine ⟨r, rad (Ideal.mem_radical_iff.mpr ⟨p, ?_⟩), hc⟩
  let g := (Finset.univ.toList.map fun i : σ => 1 - euler (k := k) i ^ (p - 1)).prod f
  obtain ⟨hg, he⟩ := euler_product p stable hf Finset.univ.toList
  suffices h : r ^ p = g by exact h.symm ▸ hg
  ext m
  rw [← map_frobenius_expand p hp, coeff_map, he]
  simp only [Finset.mem_toList, Finset.mem_univ, forall_const]
  split
  · next h =>
    obtain ⟨d, rfl⟩ := factor_index p h
    rw [coeff_expand_smul, frobenius_def, hc]
  · next h =>
    obtain ⟨i, hi⟩ := not_forall.mp h
    rw [coeff_expand_of_not_dvd p hp _ hi, map_zero]

end
/-- Lemma 7.2, the ideal after elimination of the linear parts. Over a perfect
field of positive characteristic every proper radical ideal of a finite-variable
power series ring stable under all partial derivatives vanishes. -/
public theorem lemma_7_2_ideal_eq_bot_proof {k σ : Type*} [Field k] [Finite σ] (p : ℕ) [Fact p.Prime]
    [CharP k p] [PerfectRing k p] (I : Ideal (MvPowerSeries σ k)) (hne : I ≠ ⊤)
    (hrad : I.IsRadical) (hder : ∀ i : σ, ∀ f ∈ I, MvPowerSeries.pderiv i f ∈ I) :
    I = ⊥ := by
  classical
  have vanish (m : σ →₀ ℕ) (f : MvPowerSeries σ k) (hf : f ∈ I) : coeff m f = 0 := by
    induction m using WellFounded.induction (measure (fun d : σ →₀ ℕ => d.degree)).wf
        generalizing f with
    | h m ih =>
      by_cases mz : m = 0
      · subst m
        rw [coeff_zero_eq_constantCoeff_apply]
        by_contra hn
        exact hne (I.eq_top_of_isUnit_mem hf
          (isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hn)))
      by_cases h : ∀ i, p ∣ m i
      · obtain ⟨d, rfl⟩ := factor_index p h
        obtain ⟨r, hr, hc⟩ := root_in_ideal p hrad hder hf
        have hd : 0 < d.degree := Nat.pos_of_ne_zero fun he =>
          mz (by rw [(degree_eq_zero_iff d).mp he, smul_zero])
        have hlt : d.degree < (p • d).degree := by
          rw [map_nsmul, smul_eq_mul]
          exact lt_mul_of_one_lt_left hd (Fact.out : p.Prime).one_lt
        rw [← hc d, ih d hlt r hr, zero_pow (Fact.out : p.Prime).ne_zero]
      obtain ⟨i, hi⟩ := not_forall.mp h
      have hn : m i ≠ 0 := fun he => hi (he ▸ dvd_zero p)
      have hs : single i 1 ≤ m := single_le_iff.mpr (Nat.pos_of_ne_zero hn)
      have hlt : (m - single i 1).degree < m.degree := by
        have he := congrArg Finsupp.degree (tsub_add_cancel_of_le hs)
        rw [map_add, degree_single] at he
        omega
      have he := ih _ hlt _ (hder i f hf)
      rw [coeff_pderiv, tsub_add_cancel_of_le hs, ← Nat.cast_add_one] at he
      have hv := congrArg (fun d : σ →₀ ℕ => d i) (tsub_add_cancel_of_le hs)
      simp only [Finsupp.add_apply, single_eq_same] at hv
      rw [hv] at he
      exact (mul_eq_zero.mp he).resolve_right fun hz =>
        hi ((CharP.cast_eq_zero_iff k p (m i)).mp hz)
  apply bot_unique
  intro f hf
  rw [Submodule.mem_bot]
  ext m
  rw [vanish m f hf, map_zero]

end FullML
