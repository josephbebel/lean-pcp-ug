import Slice.Harmonic.Gaussian.Parseval
import Invariance.FKMW.Influence.Coeff.PureDegree
import Invariance.FKMW.Influence.Coeff.Basic
import Slice.Harmonic.Extension.Defs
import Slice.Harmonic.JohnsonEigenvalue
import Slice.Harmonic.FallingFactorialApprox
import Boolean.Cube.L2
open Slice.MultilinearPoly
open Finset

namespace Invariance.FKMW
open Boolean Slice

open BigOperators

/-!
# Gaussian Parseval identity for `bcTwo`

`bcTwo p i j` is the coefficient-difference polynomial obtained by moving coordinates `i, j` of
`p` to the last two positions and applying `bcLastTwo`. This file records that the Gaussian mean of
its square equals the sum of its squared coefficients (Parseval for multilinear polynomials in
independent standard Gaussians), as used when comparing coefficient sums with slice norms in the
influence estimates of Filmus–Kindler–Mossel–Wimmer, *Invariance principle on the slice*.
-/

section GaussianCoeff

variable {m : ℕ} [DecidableEq (Fin (m + 2))]

/-- Parseval for `bcTwo`: the Gaussian mean of `(bcTwo p i j)²` is the sum of its squared
coefficients. -/
lemma gaussianMean_eval_sq_eq_sum_bcTwo_coeff_sq
    (p : MultilinearPoly (m + 2)) (i j : Fin (m + 2)):
    Gaussian.gaussianMean m (fun x => ((bcTwo (p := p) i j).eval x) ^ 2) =
      ∑ S : Finset (Fin m), (bcTwo (p := p) i j).coeff S ^ 2 := by
  simpa using
    (gaussianMean_eval_sq_eq_sum_coeff_sq (n := m) (p := bcTwo (p := p) i j))

end GaussianCoeff

end Invariance.FKMW
