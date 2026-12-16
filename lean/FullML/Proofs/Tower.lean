-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import FullML.Defs
public import Mathlib.Algebra.Module.NatInt

/-! Divisibility in the Tate module in Proposition 6.4. -/

namespace FullML

/-- Descend a fixed number of levels in any compatible tower. -/
public theorem descend_tower {A : Type*} [AddCommGroup A] (p : ℕ) (u : ℕ → A)
    (hu : ∀ i, p • u (i + 1) = u i) (i c : ℕ) :
    p ^ c • u (i + c) = u i := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [pow_succ, mul_smul, ← Nat.add_assoc, hu, ih]

public theorem prop_6_4_tate_kernel_proof {A : Type*} [AddCommGroup A] (p c : ℕ) (u : ℕ → A)
    (hu : ∀ i, p • u (i + 1) = u i) (_hu0 : u 0 = 0) :
    u c = 0 ↔ ∃ v : ℕ → A, (∀ i, p • v (i + 1) = v i) ∧ v 0 = 0 ∧ ∀ i, p ^ c • v i = u i := by
  constructor
  · intro hc
    exact ⟨fun i => u (i + c), fun i => by
      change p • u (i + 1 + c) = u (i + c)
      rw [Nat.add_right_comm, hu], by simpa using hc, fun i => descend_tower p u hu i c⟩
  · rintro ⟨v, hv, hv0, h⟩
    rw [← h c]
    simpa using (descend_tower p v hv 0 c).trans hv0

end FullML
