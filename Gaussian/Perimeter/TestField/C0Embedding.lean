import Gaussian.Perimeter.TestField.Functions
import Gaussian.Perimeter.TestField.Normed
import Mathlib.Topology.ContinuousMap.ZeroAtInfty
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Embedding `C¹_c` tests into `C₀`

The coordinate measures of a set of finite Gaussian perimeter come from a Riesz–Markov–Kakutani
representation theorem. On a non-compact locally compact space, the Banach space whose bounded
linear functionals are represented by finite regular signed measures is `C₀(X, ℝ)`, the continuous
functions vanishing at infinity.

This file provides the maps from compactly supported `C¹` test functions and vector fields to
`C₀`. Since compactly supported functions vanish at infinity, the construction is direct.
-/

open scoped ZeroAtInfty

namespace Gaussian

noncomputable section

namespace C1cScalar

variable {n : ℕ}

local instance instNormedAddCommGroupC0Embedding :
    NormedAddCommGroup (C₀((Fin n → ℝ), ℝ)) :=
  ZeroAtInftyContinuousMap.instNormedAddCommGroup

/-- View a compactly supported `C¹` scalar test function as a continuous function vanishing at
infinity. -/
def toC0 (φ : C1cScalar n) : C₀((Fin n → ℝ), ℝ) where
  toFun := φ.toFun
  continuous_toFun := φ.contDiff.continuous
  zero_at_infty' := by
    -- Compact support implies vanishing at infinity.
    simpa using (HasCompactSupport.is_zero_at_infty (f := φ.toFun) φ.hasCompactSupport)

@[simp] lemma toC0_apply (φ : C1cScalar n) (x : Fin n → ℝ) : toC0 (n := n) φ x = φ x := rfl

@[simp] lemma toC0_toBCF_apply (φ : C1cScalar n) (x : Fin n → ℝ) :
    (toC0 (n := n) φ).toBCF x = φ x := rfl

lemma toC0_toBCF_eq_toBCF (φ : C1cScalar n) :
    (toC0 (n := n) φ).toBCF = C1cScalar.toBCF (n := n) φ := by
  rfl

/-- `toC0` as an additive group homomorphism `C1cScalar n →+ C₀(ℝⁿ, ℝ)`. -/
def toC0AddHom (n : ℕ) : C1cScalar n →+ C₀((Fin n → ℝ), ℝ) where
  toFun := toC0 (n := n)
  map_zero' := by
    ext x
    simp [toC0, C1cScalar.zero_apply]
  map_add' φ ψ := by
    ext x
    simp [toC0, C1cScalar.add_apply]

/-- `toC0` as an `ℝ`-linear map `C1cScalar n →ₗ[ℝ] C₀(ℝⁿ, ℝ)`. -/
def toC0Linear (n : ℕ) : C1cScalar n →ₗ[ℝ] C₀((Fin n → ℝ), ℝ) where
  toFun := toC0 (n := n)
  map_add' φ ψ := by
    ext x
    simp [toC0, C1cScalar.add_apply]
  map_smul' c φ := by
    ext x
    simp [toC0, C1cScalar.smul_apply]

theorem toC0_injective : Function.Injective (toC0 (n := n)) := by
  intro φ ψ h
  ext x
  have : toC0 (n := n) φ x = toC0 (n := n) ψ x := by simp [h]
  simpa using this

theorem norm_toC0_eq_norm (φ : C1cScalar n) : ‖toC0 (n := n) φ‖ = ‖φ‖ := by
  -- Both norms are induced by the inclusion into `BoundedContinuousFunction`.
  rfl

end C1cScalar

namespace C1cField

variable {n : ℕ}

/-- View a compactly supported `C¹` vector-field test as a `C₀` map into `ℝⁿ`. -/
def toC0 (F : C1cField n) : C₀((Fin n → ℝ), (Fin n → ℝ)) where
  toFun := F.toFun
  continuous_toFun := F.contDiff.continuous
  zero_at_infty' := by
    simpa using (HasCompactSupport.is_zero_at_infty (f := F.toFun) F.hasCompactSupport)

@[simp] lemma toC0_apply (F : C1cField n) (x : Fin n → ℝ) : toC0 (n := n) F x = F x := rfl

end C1cField

end
end Gaussian
