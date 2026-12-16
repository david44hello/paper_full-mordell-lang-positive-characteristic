-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import FullML.Defs
public import Mathlib.Algebra.Group.End
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.Instances.Real.Lemmas

/-! The primitive representative and comparison of separated scales in §5.1. -/

open Filter Topology

namespace FullML

public theorem sec5_1_scale_decomposition_proof {U : Type*} [AddCommGroup U] (F : U ≃+ U)
    (M : AddSubgroup U) (hFM : ∀ y ∈ M, F y ∈ M)
    (hsep : ∀ x : U, (∀ r : ℕ, ∃ y ∈ M, (F.toEquiv ^ r) y = x) → x = 0)
    (x : U) (hx0 : x ≠ 0) (hxV : ∃ r : ℕ, (F.toEquiv ^ r) x ∈ M) :
    ∃! hw : ℤ × U, hw.2 ∈ M ∧ (∀ y ∈ M, F y ≠ hw.2) ∧ (F.toEquiv ^ hw.1) hw.2 = x := by
  let T : Equiv.Perm U := F.toEquiv
  let P (z : ℤ) := (T ^ z) x ∈ M
  have step (z : ℤ) : (T ^ (z + 1)) x = F ((T ^ z) x) := by
    rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply]
    rfl
  have up {a b : ℤ} (hab : a ≤ b) (ha : P a) : P b := by
    obtain ⟨n, hn⟩ : ∃ n : ℕ, b = a + n := ⟨(b - a).toNat, by omega⟩
    rw [hn]
    clear hn hab
    induction n with
    | zero => simpa using ha
    | succ n ih =>
      unfold P
      rw [Nat.cast_succ, ← add_assoc, step]
      exact hFM _ ih
  obtain ⟨r, hr⟩ := not_forall.mp (mt (hsep x) hx0)
  have bound : ∀ z, P z → -(r : ℤ) ≤ z := by
    intro z hz
    by_contra! h
    apply hr
    refine ⟨_, up h.le hz, ?_⟩
    change (T ^ r) ((T ^ (-(r : ℤ))) x) = x
    rw [← Equiv.Perm.mul_apply, ← zpow_natCast, ← zpow_add, add_neg_cancel, zpow_zero,
      Equiv.Perm.one_apply]
  obtain ⟨k, hk⟩ := hxV
  obtain ⟨m, hm, least⟩ := Int.exists_least_of_bdd (P := P) ⟨_, bound⟩
    ⟨k, by unfold P; rw [zpow_natCast]; exact hk⟩
  refine ⟨(-m, (T ^ m) x), ⟨hm, ?_, ?_⟩, ?_⟩
  · intro y hy he
    change F y = (T ^ m) x at he
    have hy' : y = (T ^ (m - 1)) x := by
      apply F.injective
      rw [he, ← step, sub_add_cancel]
    have hprev := least (m - 1) (by unfold P; rwa [← hy'])
    omega
  · change (T ^ (-m)) ((T ^ m) x) = x
    rw [← Equiv.Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero, Equiv.Perm.one_apply]
  · rintro ⟨a, y⟩ ⟨hy, shell, he⟩
    change (T ^ a) y = x at he
    have eqy : (T ^ (-a)) x = y := by
      rw [← he, ← Equiv.Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero,
        Equiv.Perm.one_apply]
    have ha := least (-a) (by unfold P; rwa [eqy])
    have hma : m = -a := by
      by_contra h
      apply shell _ (up (show m ≤ -a - 1 by omega) hm)
      change F ((T ^ (-a - 1)) x) = y
      rw [← step, sub_add_cancel, eqy]
    exact Prod.ext (show a = -m by omega) (by change y = (T ^ m) x; rw [hma, eqy])

/-- Consecutive separation implies separation between any earlier and later scales. -/
private theorem ratio_zero {ι : Type*} (l : Filter ι) {r : ℕ} (s : Fin r → ι → ℝ)
    (hpos : ∀ i n, 0 < s i n)
    (hsep : ∀ (i : ℕ) (h : i + 1 < r),
      Tendsto (fun n => s ⟨i, by omega⟩ n / s ⟨i + 1, h⟩ n) l (𝓝 0))
    (i j : Fin r) (hij : i < j) :
    Tendsto (fun n => s i n / s j n) l (𝓝 0) := by
  rcases j with ⟨j, hj⟩
  change i.val < j at hij
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases he : i.val = j
    · subst j
      exact hsep i.val hj
    have h := (ih (by omega) (by omega)).mul (hsep j hj)
    simpa only [zero_mul, div_mul_div_cancel₀ (hpos ⟨j, by omega⟩ _).ne'] using h

public theorem sec5_1_last_index_proof {ι : Type*} (l : Filter ι) {r : ℕ} (s : Fin r → ι → ℝ)
    (hpos : ∀ i n, 0 < s i n)
    (hsep : ∀ (i : ℕ) (h : i + 1 < r),
      Tendsto (fun n => s ⟨i, by omega⟩ n / s ⟨i + 1, h⟩ n) l (𝓝 0))
    (c c' : Fin r → ℝ) (j : Fin r) (hj : c' j < c j) (hlast : ∀ i, j < i → c i = c' i) :
    ∀ᶠ n in l, ∑ i, c' i * s i n < ∑ i, c i * s i n := by
  let δ := c j - c' j
  have term (i : Fin r) :
      Tendsto (fun n => (c i - c' i) * s i n / s j n) l (𝓝 (if i = j then δ else 0)) := by
    rcases lt_trichotomy i j with hij | rfl | hji
    · simpa only [ite_eq_right hij.ne, mul_zero, ← mul_div_assoc] using
        (ratio_zero l s hpos hsep i j hij).const_mul (c i - c' i)
    · simp only [mul_div_cancel_right₀ _ (hpos _ _).ne']
      exact tendsto_const_nhds
    · simp only [ite_eq_right hji.ne', hlast i hji, sub_self, zero_mul, zero_div]
      exact tendsto_const_nhds
  have h := tendsto_finsetSum Finset.univ (fun i _ => term i)
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
  filter_upwards [h.eventually_const_lt (show 0 < δ from sub_pos.mpr hj)] with n hn
  have hscale := hpos j n
  simp only [div_eq_mul_inv, ← Finset.sum_mul, sub_mul, Finset.sum_sub_distrib] at hn
  rw [← sub_mul] at hn
  exact sub_pos.mp (pos_of_mul_pos_left hn (inv_nonneg.mpr hscale.le))

end FullML
