import Gaussian.OU.PointwiseComparison
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory

open Classical

noncomputable section

namespace OrnsteinUhlenbeck

variable {n : ℕ}

/-!
# Spacetime differentiability of the Mehler path

This file computes the Fréchet derivative of the Ornstein–Uhlenbeck (Mehler) path

`(t, x) ↦ ouPath t x z = ouSigma t • z + ouRho t • x`,

viewed as a function on the product space `ℝ × (Fin n → ℝ)`, at points with `t > 0`.

It is used in the spacetime chain rule and for differentiation under the Gaussian integral in
the Ornstein–Uhlenbeck semigroup.
-/

/-- The space variable `Fin n → ℝ`. -/
abbrev Space (n : ℕ) : Type := Fin n → ℝ

/-- The spacetime `ℝ × (Fin n → ℝ)`, with time first. -/
abbrev TimeSpace (n : ℕ) : Type := ℝ × Space n

/-- The Fréchet derivative of `(t, x) ↦ ouPath t x z` at `(t, x)`: it sends `(a, v)` to
`a • ouPathDeriv t x z + ouRho t • v`. -/
noncomputable def ouPathFDeriv (t : ℝ) (x z : Space n) : TimeSpace n →L[ℝ] Space n :=
  (ContinuousLinearMap.fst ℝ ℝ (Space n)).smulRight (ouPathDeriv (n := n) t x z)
    + (ouRho t) • (ContinuousLinearMap.snd ℝ ℝ (Space n))

lemma ouPathFDeriv_apply (t : ℝ) (x z : Space n) (p : TimeSpace n) :
    ouPathFDeriv (n := n) t x z p = p.1 • ouPathDeriv (n := n) t x z + ouRho t • p.2 := by
  simp [ouPathFDeriv]

/-- For `t > 0`, the Mehler path `(t, x) ↦ ouPath t x z` has Fréchet derivative
`ouPathFDeriv t x z` at `(t, x)`. -/
theorem hasFDerivAt_ouPath_timeSpace {t : ℝ} (ht : 0 < t) (x z : Space n) :
    HasFDerivAt (fun p : TimeSpace n => ouPath (n := n) p.1 p.2 z)
      (ouPathFDeriv (n := n) t x z) (t, x) := by
  classical
  -- Reduce to coordinatewise `HasFDerivAt` and reassemble via `hasFDerivAt_pi`.
  have hρ_t : HasDerivAt ouRho (-ouRho t) t := hasDerivAt_ouRho (s := t)
  have hσ_t : HasDerivAt ouSigma (Real.exp (-2 * t) / ouSigma t) t := hasDerivAt_ouSigma (s := t) ht
  have hρ :
      HasFDerivAt (fun p : TimeSpace n => ouRho p.1)
        (-(ouRho t • ContinuousLinearMap.fst ℝ ℝ (Space n))) (t, x) := by
    change HasFDerivAt (ouRho ∘ Prod.fst)
      (-(ouRho t • ContinuousLinearMap.fst ℝ ℝ (Space n))) (t, x)
    simpa [neg_smul] using hρ_t.comp_hasFDerivAt (t, x)
      (hasFDerivAt_fst : HasFDerivAt (@Prod.fst ℝ (Space n))
        (ContinuousLinearMap.fst ℝ ℝ (Space n)) (t, x))
  have hσ :
      HasFDerivAt (fun p : TimeSpace n => ouSigma p.1)
        ((Real.exp (-2 * t) / ouSigma t) • ContinuousLinearMap.fst ℝ ℝ (Space n)) (t, x) := by
    change HasFDerivAt (ouSigma ∘ Prod.fst)
      ((Real.exp (-2 * t) / ouSigma t) • ContinuousLinearMap.fst ℝ ℝ (Space n)) (t, x)
    exact hσ_t.comp_hasFDerivAt (t, x)
      (hasFDerivAt_fst : HasFDerivAt (@Prod.fst ℝ (Space n))
        (ContinuousLinearMap.fst ℝ ℝ (Space n)) (t, x))
  have hproj (i : Fin n) :
      HasFDerivAt (fun p : TimeSpace n => p.2 i)
        ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ ℝ (Space n))) (t, x) := by
    change HasFDerivAt
      (⇑((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ ℝ (Space n))))
      ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ ℝ (Space n))) (t, x)
    exact ContinuousLinearMap.hasFDerivAt
      ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ ℝ (Space n))) (x := (t, x))

  have hcoord :
      ∀ i : Fin n,
        HasFDerivAt (fun p : TimeSpace n => ouPath (n := n) p.1 p.2 z i)
          ((ouPathDeriv (n := n) t x z i) • ContinuousLinearMap.fst ℝ ℝ (Space n) +
            (ouRho t) • (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ ℝ (Space n)))
          (t, x) := by
    intro i
    have hmul1 :
        HasFDerivAt (fun p : TimeSpace n => ouRho p.1 * p.2 i)
          (ouRho t • ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ ℝ (Space n))) +
            -(x i • ouRho t • ContinuousLinearMap.fst ℝ ℝ (Space n)))
          (t, x) := by
      -- `HasFDerivAt.mul` returns the time contribution as a scalar multiple of `fst`.
      change HasFDerivAt ((fun p : TimeSpace n => ouRho p.1) * fun p : TimeSpace n => p.2 i)
        (ouRho t • ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ ℝ (Space n))) +
          -(x i • ouRho t • ContinuousLinearMap.fst ℝ ℝ (Space n)))
        (t, x)
      simpa [mul_comm, mul_left_comm, mul_assoc, sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using
        (hρ.mul (hproj i))
    have hmul2_raw :
        HasFDerivAt (fun p : TimeSpace n => (z i) * ouSigma p.1)
          ((z i) • ((Real.exp (-2 * t) / ouSigma t) • ContinuousLinearMap.fst ℝ ℝ (Space n))) (t, x) := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using (hσ.mul_const (z i))
    have hadd := hmul1.add hmul2_raw
    have hLHS :
        (fun p : TimeSpace n => ouRho p.1 * p.2 i + z i * ouSigma p.1) =
          fun p : TimeSpace n => ouPath (n := n) p.1 p.2 z i := by
      funext p
      simp [ouPath, ouRho, ouSigma, mul_comm, add_comm]
    have htime :
        -(x i * ouRho t) + z i * (Real.exp (-(t * 2)) / ouSigma t) = ouPathDeriv (n := n) t x z i := by
      -- Normalize both sides to the definition of `ouPathDeriv`.
      have hexp : Real.exp (-(t * 2)) = Real.exp (-2 * t) := by
        congr 1; ring
      -- `ouPathDeriv` is `(-ouRho t) * x i + (exp(-2t)/σ(t)) * z i`; commute and reassociate
      -- into the target form.
      simp [ouPathDeriv, hexp, mul_comm]
    -- Rewrite the derivative map produced by `mul`/`add` into the desired split form.
    have hD :
        (ouRho t • (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ ℝ (Space n)) +
            -(x i • ouRho t • ContinuousLinearMap.fst ℝ ℝ (Space n)) +
              (z i) • ((Real.exp (-(t * 2)) / ouSigma t) • ContinuousLinearMap.fst ℝ ℝ (Space n)))
          =
          (ouPathDeriv (n := n) t x z i) • ContinuousLinearMap.fst ℝ ℝ (Space n) +
            ouRho t • (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ ℝ (Space n)) := by
      ext p <;>
        simp [htime, mul_comm, add_comm, add_left_comm, add_assoc]
    -- `hadd` already has the correct LHS; adjust its derivative using `hD`.
    have hadd' :
        HasFDerivAt (fun p : TimeSpace n => ouRho p.1 * p.2 i + z i * ouSigma p.1)
          ((ouPathDeriv (n := n) t x z i) • ContinuousLinearMap.fst ℝ ℝ (Space n) +
            ouRho t • (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ ℝ (Space n))) (t, x) := by
      -- `hadd`'s derivative is a sum; rewrite it using `hD`.
      change HasFDerivAt
        ((fun p : TimeSpace n => ouRho p.1 * p.2 i) +
          fun p : TimeSpace n => z i * ouSigma p.1)
        ((ouPathDeriv (n := n) t x z i) • ContinuousLinearMap.fst ℝ ℝ (Space n) +
          ouRho t • (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ ℝ (Space n)))
        (t, x)
      simpa [hD, add_assoc, sub_eq_add_neg, mul_assoc, mul_left_comm, mul_comm] using hadd
    simpa [hLHS] using hadd'

  have hPi :
      HasFDerivAt (fun p : TimeSpace n => ouPath (n := n) p.1 p.2 z)
        (ContinuousLinearMap.pi fun i =>
          (ouPathDeriv (n := n) t x z i) • ContinuousLinearMap.fst ℝ ℝ (Space n) +
            (ouRho t) • (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ ℝ (Space n)))
        (t, x) := by
    simpa [hasFDerivAt_pi] using (hasFDerivAt_pi.2 hcoord)

  have hDeriv_eq :
      (ContinuousLinearMap.pi fun i =>
          (ouPathDeriv (n := n) t x z i) • ContinuousLinearMap.fst ℝ ℝ (Space n) +
            (ouRho t) • (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ ℝ (Space n)))
        =
        ouPathFDeriv (n := n) t x z := by
    refine ContinuousLinearMap.ext ?_
    intro p
    ext i
    -- Expand both sides on the test input `p = (a, v)`.
    simp [ouPathFDeriv, ouPathDeriv, mul_comm]

  simpa [hDeriv_eq] using hPi

end OrnsteinUhlenbeck
end
end Gaussian
