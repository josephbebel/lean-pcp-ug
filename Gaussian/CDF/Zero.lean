import Gaussian.CDF.Basic
import Gaussian.CDF.Neg

/-!
# The standard normal CDF at zero

`Φ(0) = 1/2`, from the symmetry `Φ(-x) = 1 - Φ(x)`.
-/

namespace Gaussian
/-- The standard normal CDF at 0 equals 1/2 (by symmetry). -/
lemma stdNormalCDF_zero : stdNormalCDF 0 = 1 / 2 := by
  have h := stdNormalCDF_neg 0
  simp only [neg_zero] at h
  linarith
end Gaussian
