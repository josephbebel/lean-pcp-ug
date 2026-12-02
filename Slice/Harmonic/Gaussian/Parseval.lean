import Slice.Harmonic.Extension.Defs
import Slice.Harmonic.JohnsonEigenvalue
import Slice.Harmonic.FallingFactorialApprox
import Boolean.Cube.L2
import Gaussian.Linear.MultilinearParseval

/-!
# Gaussian Parseval for multilinear polynomials

Under the standard Gaussian measure, `E[p(x)²] = ∑_S coeff_S²` for a multilinear polynomial `p`
(`gaussianMean_eval_sq_eq_sum_coeff_sq`).
-/

open Finset

namespace Slice
open Boolean

open BigOperators
open MultilinearPoly

section GaussianBridge

variable {n : ℕ}

/-- Gaussian Parseval: under the standard Gaussian measure, `E[p(x)²] = ∑_S coeff_S²` for a
multilinear polynomial `p`. -/
lemma gaussianMean_eval_sq_eq_sum_coeff_sq (p : MultilinearPoly n) :
    Gaussian.gaussianMean n (fun x => (p.eval x) ^ 2) =
      ∑ S : Finset (Fin n), (p.coeff S) ^ 2 := by
  simpa [pow_two, mul_comm, mul_left_comm, mul_assoc] using
    (Gaussian.Multilinear.gaussianMean_eval_sq (n := n) (p := p))

end GaussianBridge

end Slice
