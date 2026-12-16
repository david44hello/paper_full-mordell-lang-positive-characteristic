-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import FullML.Defs
public import FullML.Proofs.Bezout
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# Group-theoretic steps

The Bézout step of Lemma 2.2, the division hull (3) of §3.2, the exponent step of Lemma 6.3,
display (12) and the torsion adjustment of Proposition 6.4, and the shift by the companion
isogeny in §8.
-/

@[expose] public section

open Polynomial

namespace FullML

/-! ### §2, Lemma 2.2 -/

theorem lemma_2_2_annihilator_proof {M : Type*} [AddCommGroup M] (φ : AddMonoid.End M)
    (P : ℤ[X]) (hP : ∀ z : ℂ, aeval z P = 0 → ∀ m : ℕ, 0 < m → z ^ m ≠ 1)
    (hPφ : aeval φ P = 0) (m : ℕ) (hm : 0 < m) (hφm : φ ^ m = 1) :
    ∃ N : ℤ, N ≠ 0 ∧ ∀ x : M, N • x = 0 := by
  obtain ⟨A, B, n, hn, hAB⟩ :=
    lemma_2_2_bezout_proof P m hm (fun ζ hζ h0 => hP ζ h0 m hm hζ)
  refine ⟨n, hn, fun x => ?_⟩
  have h := congrArg (aeval φ) hAB
  simp only [map_add, map_mul, hPφ, map_sub, map_pow, aeval_X, hφm, map_one, sub_self,
    mul_zero, add_zero, aeval_C] at h
  have hx := congrArg (fun f : AddMonoid.End M => f x) h
  have h0 : (0 : AddMonoid.End M) x = 0 := rfl
  have h2 : (algebraMap ℤ (AddMonoid.End M) n) x = n • x := by simp
  simp only [h0] at hx
  rw [← h2, ← hx]

/-! ### §3.2, display (3) -/

private theorem pow_smul_eq_zero {p : ℕ} [Fact p.Prime] {U : Type*} [AddCommGroup U]
    [Module ℤ_[p] U] (htf : ∀ x : U, (p : ℤ_[p]) • x = 0 → x = 0) (a : ℕ) (x : U)
    (hx : ((p : ℤ_[p]) ^ a) • x = 0) : x = 0 := by
  induction a generalizing x with
  | zero => simpa using hx
  | succ a ih =>
    apply ih
    apply htf
    rw [← mul_smul, ← pow_succ']
    exact hx

theorem sec3_2_division_hull_proof {p : ℕ} [Fact p.Prime] {U : Type*} [AddCommGroup U]
    [Module ℤ_[p] U] (F : Module.End ℤ_[p] U) (M : Submodule ℤ_[p] U)
    (htf : ∀ x : U, (p : ℤ_[p]) • x = 0 → x = 0)
    (hshrink : ∀ a : ℕ, ∃ r : ℕ, ∀ x ∈ M, ∃ y ∈ M, (F ^ r) x = ((p : ℤ_[p]) ^ a) • y)
    (x : U) (m : ℤ) (hm : m ≠ 0) (hx : (m : ℤ_[p]) • x ∈ M) :
    ∃ r : ℕ, (F ^ r) x ∈ M := by
  -- in `ℤ_p` write `m = v p^a` with `v` a unit (the prime-to-`p` part of `m`)
  have hm' : (m : ℤ_[p]) ≠ 0 := by exact_mod_cast hm
  obtain ⟨v, a, hva⟩ : ∃ (v : ℤ_[p]ˣ) (a : ℕ), (m : ℤ_[p]) = v * (p : ℤ_[p]) ^ a :=
    ⟨_, _, PadicInt.unitCoeff_spec hm'⟩
  have hpa : ((p : ℤ_[p]) ^ a) • x ∈ M := by
    have h1 : ((↑v⁻¹ : ℤ_[p]) • ((m : ℤ_[p]) • x)) ∈ M := M.smul_mem _ hx
    rwa [smul_smul, hva, ← mul_assoc, Units.inv_mul, one_mul] at h1
  obtain ⟨r, hr⟩ := hshrink a
  obtain ⟨y, hy, hFy⟩ := hr _ hpa
  refine ⟨r, ?_⟩
  have hzero : ((p : ℤ_[p]) ^ a) • ((F ^ r) x - y) = 0 := by
    rw [smul_sub, ← LinearMap.map_smul, hFy, sub_self]
  rwa [← sub_eq_zero.1 (pow_smul_eq_zero htf a _ hzero)] at hy

/-! ### §6.2, end of the proof of Lemma 6.3 -/

theorem lemma_6_3_exponent_proof {A : Type*} [AddCommGroup A] (p : ℕ) [hp : Fact p.Prime]
    (i : ℕ) (hA : ∀ x : A, p ^ i • x = 0) (I : AddSubgroup A) (D c : ℕ) (hI0 : I.index ≠ 0)
    (hI : I.index ≤ D) (hc : D ≤ p ^ c) :
    ∀ x : A, p ^ c • x ∈ I := by
  intro x
  have : I.FiniteIndex := ⟨hI0⟩
  set y : A ⧸ I := (x : A ⧸ I)
  have hy : p ^ i • y = 0 := by
    rw [← QuotientAddGroup.mk_nsmul, hA, QuotientAddGroup.mk_zero]
  obtain ⟨a, -, hord⟩ := (Nat.dvd_prime_pow hp.out).1 (addOrderOf_dvd_of_nsmul_eq_zero hy)
  have hcard : addOrderOf y ∣ Nat.card (A ⧸ I) := addOrderOf_dvd_natCard y
  have hle : p ^ a ≤ p ^ c := by
    rw [← hord]
    exact (Nat.le_of_dvd (Nat.pos_of_ne_zero hI0) hcard).trans (hI.trans hc)
  have hac : a ≤ c := (Nat.pow_le_pow_iff_right hp.out.one_lt).1 hle
  have hyc : p ^ c • y = 0 := by
    rw [show p ^ c = p ^ (c - a) * p ^ a by rw [← pow_add]; congr 1; omega, mul_nsmul',
      ← hord, addOrderOf_nsmul_eq_zero, nsmul_zero]
  rwa [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at hyc

/-! ### §6.3, display (12) -/

private theorem image_pow_eq {A : Type*} [AddCommGroup A] (p : ℕ) (Y : ℕ → Set A)
    (hY : ∀ i, (fun x : A => p • x) '' Y (i + 1) = Y i) (j k : ℕ) :
    (fun x : A => p ^ k • x) '' Y (j + k) = Y j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show j + (k + 1) = (j + k) + 1 by omega, ← ih, ← hY (j + k), Set.image_image]
    congr 1
    funext x
    rw [pow_succ, mul_nsmul']

private theorem pow_surj {A : Type*} [AddCommGroup A] (p : ℕ)
    (hdiv : ∀ y : A, ∃ x : A, p • x = y) (k : ℕ) (y : A) : ∃ x : A, p ^ k • x = y := by
  induction k generalizing y with
  | zero => exact ⟨y, by simp⟩
  | succ k ih =>
    obtain ⟨x₁, hx₁⟩ := ih y
    obtain ⟨x₂, hx₂⟩ := hdiv x₁
    exact ⟨x₂, by rw [pow_succ, mul_nsmul', hx₂, hx₁]⟩

theorem prop_6_4_eq12_proof {A : Type*} [AddCommGroup A] (p c : ℕ)
    (hdiv : ∀ y : A, ∃ x : A, p • x = y) (Y : ℕ → Set A)
    (hY : ∀ i, (fun x : A => p • x) '' Y (i + 1) = Y i)
    (h11 : ∀ i, ∀ u : A, p ^ i • u = 0 → ∀ y ∈ Y i, p ^ c • u + y ∈ Y i) :
    ∀ i, c ≤ i → Y i = (fun x : A => p ^ (i - c) • x) ⁻¹' Y c := by
  intro i hi
  obtain ⟨k, rfl⟩ : ∃ k, i = c + k := ⟨i - c, by omega⟩
  rw [Nat.add_sub_cancel_left]
  ext x
  constructor
  · intro hx
    rw [Set.mem_preimage, ← image_pow_eq p Y hY c k]
    exact ⟨x, hx, rfl⟩
  · intro hx
    rw [Set.mem_preimage, ← image_pow_eq p Y hY c k] at hx
    obtain ⟨y, hy, hxy⟩ := hx
    have hxy' : p ^ k • y = p ^ k • x := hxy
    obtain ⟨w, hw⟩ := pow_surj p hdiv c (x - y)
    have hw0 : p ^ (c + k) • w = 0 := by
      rw [pow_add, mul_comm, mul_nsmul', hw, smul_sub, hxy', sub_self]
    have := h11 (c + k) w hw0 y hy
    rwa [hw, sub_add_cancel] at this

/-! ### §6.3, the torsion adjustment -/

theorem prop_6_4_torsion_adjust_proof {G : Type*} [AddCommGroup G] (S : AddSubgroup G) (N : ℕ)
    (hS : ∀ s ∈ S, ∃ s' ∈ S, N • s' = s) (x : G) (hx : N • x ∈ S) :
    ∃ s ∈ S, N • (x - s) = 0 := by
  obtain ⟨s', hs', he⟩ := hS _ hx
  exact ⟨s', hs', by rw [smul_sub, he, sub_self]⟩

/-! ### §8, the shift by the companion isogeny -/

theorem sec8_companion_shift_proof {M E : Type*} [AddCommGroup M] [AddCommGroup E] {n : ℕ}
    (b : Fin (n + 1) → ℤ) (F : AddMonoid.End M)
    (hF : aeval F (X ^ (n + 1) + ∑ i : Fin (n + 1), C (b i) * X ^ (i : ℕ)) = 0)
    (Ψ : M →+ E) (d : M) :
    (fun i => ∑ j, companionD b i j • Ψ ((F ^ (j : ℕ)) d)) =
      fun i : Fin (n + 1) => Ψ ((F ^ (i : ℕ)) (F d)) := by
  have hFd : (F ^ (n + 1)) d + ∑ i : Fin (n + 1), b i • (F ^ (i : ℕ)) d = 0 := by
    have h1 := congrArg (fun f : AddMonoid.End M => f d) hF
    simp only [map_add, map_sum, map_mul, map_pow, aeval_X, aeval_C] at h1
    have e1 : ∀ (f g : AddMonoid.End M) (y : M), (f + g) y = f y + g y := fun _ _ _ => rfl
    have e2 : ∀ (f : Fin (n + 1) → AddMonoid.End M) (y : M), (∑ i, f i) y = ∑ i, f i y :=
      fun f y => AddMonoidHom.finsetSum_apply _ _ _
    rw [e1, e2] at h1
    have h0 : (0 : AddMonoid.End M) d = 0 := rfl
    rw [h0] at h1
    rw [← h1]
    congr 1
  funext i
  have hshift : (F ^ (i : ℕ)) (F d) = (F ^ ((i : ℕ) + 1)) d := by
    rw [pow_succ]; rfl
  rw [hshift]
  by_cases hi : (i : ℕ) < n
  · simp only [companionD, hi, ↓reduceIte]
    rw [Finset.sum_eq_single ⟨i + 1, by omega⟩]
    · simp
    · intro j _ hj
      have : (j : ℕ) ≠ i + 1 := fun h => hj (Fin.ext h)
      simp [this]
    · simp
  · have hin : (i : ℕ) = n := by omega
    simp only [companionD, hi, ↓reduceIte]
    rw [hin, eq_neg_of_add_eq_zero_left hFd]
    simp [map_neg, map_sum, map_zsmul, neg_smul, Finset.sum_neg_distrib]

end FullML
