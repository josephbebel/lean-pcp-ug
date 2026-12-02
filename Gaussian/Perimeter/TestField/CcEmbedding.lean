import Gaussian.Perimeter.TestField.Functions
import Mathlib.Topology.ContinuousMap.CompactlySupported

/-!
# `C¹_c` test functions as elements of `C_c`

This file views the `C¹_c` scalar test functions (`C1cScalar`) and vector fields (`C1cField`) as
compactly supported continuous functions, i.e. elements of `C_c`.
-/

namespace Gaussian

open scoped CompactlySupported

noncomputable section

variable {n : ℕ}

namespace C1cScalar

/-- View a `C¹_c` scalar test function as an element of `C_c`. -/
def toCc (φ : C1cScalar n) : C_c(Fin n → ℝ, ℝ) where
  toContinuousMap :=
    { toFun := φ.toFun
      continuous_toFun := φ.contDiff.continuous }
  hasCompactSupport' := φ.hasCompactSupport

@[simp] lemma toCc_apply (φ : C1cScalar n) (x : Fin n → ℝ) : φ.toCc x = φ x := rfl

end C1cScalar

namespace C1cField

/-- View a `C¹_c` vector field as an element of `C_c`. -/
def toCc (F : C1cField n) : C_c(Fin n → ℝ, Fin n → ℝ) where
  toContinuousMap :=
    { toFun := F.toFun
      continuous_toFun := F.contDiff.continuous }
  hasCompactSupport' := F.hasCompactSupport

@[simp] lemma toCc_apply (F : C1cField n) (x : Fin n → ℝ) : F.toCc x = F x := rfl

end C1cField

end

end Gaussian
