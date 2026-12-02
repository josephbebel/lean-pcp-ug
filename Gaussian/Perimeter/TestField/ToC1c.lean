import Gaussian.Perimeter.Basic
import Gaussian.Perimeter.TestField.Functions

/-!
# From `GaussianTestField` to `C1cField`

Two notions of test vector field are used for Gaussian perimeter and the Gauss–Green formula:

* `GaussianTestField n`: `C¹_c` and pointwise bounded by `1` in `l2Norm` (the class used to define
  Gaussian perimeter);
* `C1cField n`: `C¹_c` without a norm bound (closed under the linear operations used to extract
  coordinates).

This file defines the map `GaussianTestField.toC1cField` that forgets the norm bound.
-/

namespace Gaussian

noncomputable section

variable {n : ℕ}

namespace GaussianTestField

/-- The `C1cField` underlying a `GaussianTestField`, forgetting the bound `l2Norm (F x) ≤ 1`. -/
def toC1cField (F : GaussianTestField n) : C1cField n where
  toFun := F.field
  contDiff := F.contDiff
  hasCompactSupport := F.hasCompactSupport

@[simp] lemma toC1cField_toFun (F : GaussianTestField n) : (toC1cField F).toFun = F.field := rfl

@[simp] lemma toC1cField_apply (F : GaussianTestField n) (x : Fin n → ℝ) :
    (toC1cField F) x = F x := rfl

end GaussianTestField

end

end Gaussian
