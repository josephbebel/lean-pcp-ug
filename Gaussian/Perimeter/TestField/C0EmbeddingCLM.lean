import Gaussian.Perimeter.TestField.C0Embedding

import Mathlib.Analysis.Normed.Operator.Extend

/-!
# `C¹_c → C₀` as a continuous linear map

To represent the coordinate distributional derivatives by measures, bounded linear functionals on
the `C¹_c` test space are extended to bounded linear functionals on `C₀`. The mathlib tool for
this is `ContinuousLinearMap.extend`, which requires a dense, uniform inducing map.

This file defines `C1cScalar.toC0` as a `ContinuousLinearMap` and proves that it is an isometry
(hence `IsUniformInducing`).
-/

namespace Gaussian

open scoped ZeroAtInfty

noncomputable section

namespace C1cScalar

open _root_.Metric

variable {n : ℕ}

local instance instNormedAddCommGroupC0EmbeddingCLM :
    NormedAddCommGroup (C₀((Fin n → ℝ), ℝ)) :=
  ZeroAtInftyContinuousMap.instNormedAddCommGroup

private lemma toC0Linear_bound (n : ℕ) :
    ∀ φ : C1cScalar n, ‖toC0Linear n φ‖ ≤ (1 : ℝ) * ‖φ‖ := by
  intro φ
  change ‖toC0 (n := n) φ‖ ≤ (1 : ℝ) * ‖φ‖
  simpa [one_mul] using (le_of_eq (norm_toC0_eq_norm (n := n) φ))

/-- The embedding `toC0` as a continuous linear map `C1cScalar n →L[ℝ] C₀(ℝⁿ, ℝ)` of norm at
most `1`; it is an isometry (`isometry_toC0CLM`). -/
def toC0CLM (n : ℕ) : C1cScalar n →L[ℝ] C₀((Fin n → ℝ), ℝ) :=
  (toC0Linear n).mkContinuous 1 (toC0Linear_bound n)

@[simp] lemma toC0CLM_apply (φ : C1cScalar n) : toC0CLM n φ = toC0 (n := n) φ := by
  ext x
  change (toC0Linear n φ) x = (toC0 (n := n) φ) x
  rfl

theorem isometry_toC0CLM : Isometry (toC0CLM n) := by
  -- `‖toC0CLM φ - toC0CLM ψ‖ = ‖φ - ψ‖` since the norm is induced by `toBCF` on both sides.
  refine AddMonoidHomClass.isometry_of_norm (f := (toC0CLM n).toLinearMap) ?_
  intro φ
  -- This is the `‖toC0 φ‖ = ‖φ‖` statement.
  simpa using (norm_toC0_eq_norm (n := n) φ)

theorem isUniformInducing_toC0CLM : IsUniformInducing (toC0CLM n) :=
  (isometry_toC0CLM (n := n)).isUniformInducing

end C1cScalar

end

end Gaussian
