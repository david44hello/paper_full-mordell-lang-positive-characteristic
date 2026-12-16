-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import FullML.Defs
public import Mathlib.Algebra.CharP.Frobenius
public import Mathlib.Data.List.FinRange

/-! Projection onto exponents divisible by the characteristic in Lemma 7.2. -/

open Finsupp MvPowerSeries

namespace FullML

variable {σ k : Type*} [Field k] {I : Ideal (MvPowerSeries σ k)}

private theorem euler_coeff (f : MvPowerSeries σ k) (i : σ) (m : σ →₀ ℕ) :
    coeff m (X i * pderiv i f) = coeff m f * (m i : k) := by
  classical
  rw [X, coeff_monomial_mul]
  split
  · next h =>
    rw [one_mul, coeff_pderiv, tsub_add_cancel_of_le h, ← Nat.cast_add_one]
    have hh := congrArg (fun d : σ →₀ ℕ => d i) (tsub_add_cancel_of_le h)
    simpa only [Finsupp.add_apply, single_eq_same] using
      congrArg (fun n : ℕ => coeff m f * (n : k)) hh
  · next h =>
    rw [single_le_iff] at h
    rw [show m i = 0 by omega, Nat.cast_zero, mul_zero]

private theorem euler_power
    (stable : ∀ (i : σ) (f : MvPowerSeries σ k), f ∈ I → pderiv i f ∈ I)
    (i : σ) (f : MvPowerSeries σ k) (hf : f ∈ I) (a : ℕ) :
    ((euler (k := k) i) ^ a) f ∈ I ∧
      ∀ m : σ →₀ ℕ, coeff m (((euler (k := k) i) ^ a) f) = coeff m f * (m i : k) ^ a := by
  induction a with
  | zero => exact ⟨hf, fun m => by rw [pow_zero, pow_zero, Module.End.one_apply, mul_one]⟩
  | succ a ih =>
    rw [pow_succ', Module.End.mul_apply]
    change X i * pderiv i _ ∈ I ∧ _
    exact ⟨I.mul_mem_left _ (stable i _ ih.1),
      fun m => by
        change coeff m (X i * pderiv i (((euler (k := k) i) ^ a) f)) = _
        rw [euler_coeff, ih.2, pow_succ, mul_assoc]⟩

variable (p : ℕ) [Fact p.Prime] [CharP k p]

private theorem cast_pow_pred {a : ℕ} (ha : ¬p ∣ a) : (a : k) ^ (p - 1) = 1 := by
  have hn : (a : k) ≠ 0 := fun h => ha ((CharP.cast_eq_zero_iff k p a).mp h)
  apply mul_right_cancel₀ hn
  rw [← pow_succ, Nat.sub_add_cancel (Nat.Prime.pos (Fact.out : p.Prime)),
    ← frobenius_def, map_natCast, one_mul]

/-- Project one variable at a time. Each step is the identity minus the
(p-1)-st iterate of the corresponding Euler operator. -/
public theorem euler_product
    (stable : ∀ (i : σ) (f : MvPowerSeries σ k), f ∈ I → pderiv i f ∈ I)
    {f : MvPowerSeries σ k} (hf : f ∈ I) (s : List σ) :
    let g := (s.map fun i => 1 - euler (k := k) i ^ (p - 1)).prod f
    g ∈ I ∧ ∀ m : σ →₀ ℕ, coeff m g = if ∀ i ∈ s, p ∣ m i then coeff m f else 0 := by
  classical
  induction s with
  | nil => exact ⟨hf, fun m => by simp⟩
  | cons i s ih =>
    obtain ⟨hg, hs⟩ := ih
    obtain ⟨hr, he⟩ := euler_power stable i _ hg (p - 1)
    simp only [List.map_cons, List.prod_cons, Module.End.mul_apply, LinearMap.sub_apply,
      Module.End.one_apply]
    refine ⟨I.sub_mem hg hr, fun m => ?_⟩
    simp only [map_sub, he, List.forall_mem_cons]
    by_cases hi : p ∣ m i
    · have hzero := (CharP.cast_eq_zero_iff k p (m i)).mpr hi
      have hpos : p - 1 ≠ 0 := Nat.sub_ne_zero_of_lt (Fact.out : p.Prime).one_lt
      simp [hi, hzero, zero_pow hpos, hs]
    · simp [hi, cast_pow_pred p hi]

public theorem lemma_7_2_projector_proof {k : Type*} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] (d : ℕ) :
    (∀ (f : MvPowerSeries (Fin d) k) (e : Fin d →₀ ℕ),
      MvPowerSeries.coeff e (projector p d f) =
        if ∀ i, p ∣ e i then MvPowerSeries.coeff e f else 0) ∧
    ∀ I : Ideal (MvPowerSeries (Fin d) k),
      (∀ i : Fin d, ∀ f ∈ I, MvPowerSeries.pderiv i f ∈ I) → ∀ f ∈ I, projector p d f ∈ I := by
  unfold projector
  rw [List.ofFn_eq_map]
  constructor
  · intro f e
    have h := euler_product p (I := ⊤) (fun _ _ _ => Submodule.mem_top)
      (f := f) Submodule.mem_top (List.finRange d)
    simpa only [List.mem_finRange, forall_const] using h.2 e
  · intro J stable f hf
    exact (euler_product p stable hf (List.finRange d)).1

end FullML
