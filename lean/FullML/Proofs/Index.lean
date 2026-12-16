-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import FullML.Defs
public import Mathlib.GroupTheory.Index

/-! Restricting the orbit of a division point in the argument for Lemma 6.3. -/

namespace FullML

public theorem lemma_6_3_index_bound_proof {Γ X A : Type*} [Group Γ] [MulAction Γ X] [AddCommGroup A]
    [Finite A] (Δ : Subgroup Γ) (D : ℕ) (hΔ : Δ.index ≠ 0) (hD : Δ.index ≤ D) (x : X)
    (I : AddSubgroup A) (hΓx : Nat.card (MulAction.orbit Γ x) = Nat.card A)
    (hΔx : Nat.card (MulAction.orbit Δ x) ≤ Nat.card I) :
    I.index ≤ D := by
  let S := MulAction.stabilizer Γ x
  have hS : S.index = Nat.card A := by
    rw [show S = MulAction.stabilizer Γ x from rfl, MulAction.index_stabilizer,
      ← Nat.card_coe_set_eq, hΓx]
  have hfinite : (S ⊓ Δ).index ≠ 0 :=
    Subgroup.index_inf_ne_zero (hS.symm ▸ Nat.card_pos.ne') hΔ
  have horbit : S.relIndex Δ ≤ Nat.card I := by
    rw [Subgroup.relIndex, show S = MulAction.stabilizer Γ x from rfl,
      MulAction.stabilizer_subgroupOf, MulAction.index_stabilizer, ← Nat.card_coe_set_eq]
    exact hΔx
  apply le_of_mul_le_mul_left _ (Nat.card_pos (α := I))
  calc
    Nat.card I * I.index = Nat.card A := I.card_mul_index
    _ = S.index := hS.symm
    _ ≤ (S ⊓ Δ).index := Nat.le_of_dvd (Nat.pos_of_ne_zero hfinite)
      (Subgroup.index_dvd_of_le inf_le_left)
    _ = S.relIndex Δ * Δ.index := Subgroup.index_inf
    _ ≤ Nat.card I * D := Nat.mul_le_mul horbit hD

end FullML
