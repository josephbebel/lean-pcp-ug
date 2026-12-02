import Invariance.Mossel.MIST.Target.Coefficient
import Invariance.Mossel.MIST.CompleteSource.Contract

/-!
# Gaussian coefficient targets in the two-sided Majority Is Stablest bound

Part of the proof of Theorem 6.3 of Mossel, "Gaussian bounds for noise correlation of
functions" (MIST, Majority Is Stablest, in Lean names), for a "complete source": a sequence of
finite probability spaces each equipped with a complete orthonormal ensemble
(`CompleteFiniteOrthonormalEnsemble`). A function on the tensor prefix then has a finite
multilinear expansion, and replacing the ensemble by independent Gaussians gives its Gaussian
coefficient target (`gaussianCoefficientTargetCoord`).

The file shows that these targets satisfy the pair regularity condition and that their raw
Gaussian means equal the finite source means. It then derives the two-sided two-function
conclusion from the remaining analytic hypotheses, namely bounds on the correlated-product error
and on the Gaussian clamp error of the targets
(`twoFunctionTwoSided_of_smoothing_and_gaussianCoefficientTargets`), and its power-law form
(`twoFunctionTwoSided_of_smoothing_and_gaussianCoefficientTargets_powerLaw`).
-/

namespace Invariance.Mossel


open Invariance.Mossel.FiniteProbabilityMass Probability

noncomputable section

namespace CompleteFiniteOrthonormalEnsemble

variable {Ω : Type*} [Fintype Ω]
variable {m k : ℕ}

/-- Coordinate `j` of the Gaussian coefficient target of a vector-valued function `F` on the
`n + 1`-coordinate tensor prefix: the multilinear expansion of `F · j` evaluated at Gaussian
coefficient inputs. -/
def gaussianCoefficientTargetCoord
    {Pseq : ℕ → FiniteProbabilityMass Ω}
    (Eseq : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (Pseq i) m)
    (n : ℕ) (F : NonemptyTensorPowerType Ω n → Fin k → ℝ) (j : Fin k) :
    (Fin (gaussianCoeffTargetDim (n + 1) m) → ℝ) → ℝ :=
  fun x => gaussianTargetVectorPrefixEval Eseq n F x j

/-- The `ρ`-correlated Gaussian product `gaussianClampedTargetProduct` of the clamped
coefficient-target coordinates `j` and `l`. -/
def gaussianCoefficientTargetProduct
    {Pseq : ℕ → FiniteProbabilityMass Ω}
    (Eseq : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (Pseq i) m)
    (n : ℕ) (F : NonemptyTensorPowerType Ω n → Fin k → ℝ)
    (ρ : ℝ) (j l : Fin k) : ℝ :=
  gaussianClampedTargetProduct (gaussianCoeffTargetDim (n + 1) m) ρ
    (gaussianCoefficientTargetCoord Eseq n F j)
    (gaussianCoefficientTargetCoord Eseq n F l)

/-- The Gaussian clamp error of coordinates `j` and `l` of the coefficient target: the sum of the
Gaussian means of their squared distances to `[0, 1]`. -/
def gaussianCoefficientTargetPairTruncMean
    {Pseq : ℕ → FiniteProbabilityMass Ω}
    (Eseq : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (Pseq i) m)
    (n : ℕ) (F : NonemptyTensorPowerType Ω n → Fin k → ℝ)
    (j l : Fin k) : ℝ :=
  gaussianPairTargetTruncMean (gaussianCoeffTargetDim (n + 1) m)
    (gaussianCoefficientTargetCoord Eseq n F j)
    (gaussianCoefficientTargetCoord Eseq n F l)

/--
Any two coordinates of a Gaussian coefficient target satisfy `GaussianTargetPairRegular`, the
regularity condition used in Gaussian truncation postprocessing.
-/
theorem gaussianCoefficientTargetPairRegular_coord
    {Pseq : ℕ → FiniteProbabilityMass Ω}
    (Eseq : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (Pseq i) m)
    (n : ℕ) (F : NonemptyTensorPowerType Ω n → Fin k → ℝ) (j l : Fin k) :
    GaussianTargetPairRegular (gaussianCoeffTargetDim (n + 1) m)
      (gaussianCoefficientTargetCoord Eseq n F j)
      (gaussianCoefficientTargetCoord Eseq n F l) := by
  change
    GaussianTargetPairRegular (gaussianCoeffTargetDim (n + 1) m)
      (fun x => gaussianTargetVectorPrefixEval Eseq n F x j)
      (fun x => gaussianTargetVectorPrefixEval Eseq n F x l)
  exact gaussianTargetVectorPrefixPairRegular_coord Eseq n F j l

/--
The Gaussian mean of coordinate `j` of the coefficient target equals the finite tensor-prefix mean
of `F · j`.
-/
theorem gaussianMean_gaussianCoefficientTargetCoord_eq_source_avg
    {Pseq : ℕ → FiniteProbabilityMass Ω}
    (Eseq : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (Pseq i) m)
    (n : ℕ) (F : NonemptyTensorPowerType Ω n → Fin k → ℝ) (j : Fin k) :
    gaussianMean (gaussianCoeffTargetDim (n + 1) m)
        (gaussianCoefficientTargetCoord Eseq n F j)
      =
    (tensorPrefixMass Pseq n).avg
        (fun x : NonemptyTensorPowerType Ω n => F x j) := by
  change
    gaussianMean (gaussianCoeffTargetDim (n + 1) m)
        (fun x => gaussianTargetVectorPrefixEval Eseq n F x j)
      =
    (tensorPrefixMass Pseq n).avg
        (fun x : NonemptyTensorPowerType Ω n => F x j)
  exact gaussianMean_gaussianTargetVectorPrefixEval_coord_eq_source_avg Eseq n F j

end CompleteFiniteOrthonormalEnsemble

namespace FiniteProbabilityMass

variable {Ω : Type*} [Fintype Ω]
variable {m n : ℕ}

/--
The two-sided two-function conclusion `CompleteSourceMISTTwoFunctionConclusion PR ρ ε f g` from
the Gaussian coefficient targets of `[0, 1]`-valued smoothings of `f` and `g`.

Hypotheses: the smoothings have the same means as `f, g` and change `E[f g]` by at most `ε/2`;
the correlated Gaussian products of the targets of `(smoothedF, smoothedG)` and
`(smoothedF, 1 - smoothedG)` are within `ηχUpper`, `ηχLower` of the finite products; their clamp
errors are at most `ζUpper`, `ζLower`; and both `truncReplacementTransferError ηχ 0 0 ζ` are at
most `ε/2`. In contrast with `twoFunctionTwoSided_of_smoothing_and_gaussianTargetTruncBounds`,
target regularity and equality of raw means are not assumed; they hold for coefficient targets by
`gaussianCoefficientTargetPairRegular_coord` and
`gaussianMean_gaussianCoefficientTargetCoord_eq_source_avg`.
-/
theorem twoFunctionTwoSided_of_smoothing_and_gaussianCoefficientTargets
    (PR : ℕ → FiniteProbabilityMass Ω)
    (ER : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (PR i) m)
    {ρ ε : ℝ}
    (hρ : 0 < ρ ∧ ρ < 1)
    (f g smoothedF smoothedG :
      NonemptyTensorPowerType Ω (n + 1) → ℝ)
    (hsmoothedF :
      ∀ x : NonemptyTensorPowerType Ω (n + 1),
        0 ≤ smoothedF x ∧ smoothedF x ≤ 1)
    (hsmoothedG :
      ∀ x : NonemptyTensorPowerType Ω (n + 1),
        0 ≤ smoothedG x ∧ smoothedG x ≤ 1)
    (hmeanF :
      (tensorPrefixMass PR (n + 1)).avg smoothedF =
        (tensorPrefixMass PR (n + 1)).avg f)
    (hmeanG :
      (tensorPrefixMass PR (n + 1)).avg smoothedG =
        (tensorPrefixMass PR (n + 1)).avg g)
    (hsmoothProduct :
      |(tensorPrefixMass PR (n + 1)).avg
          (fun x : NonemptyTensorPowerType Ω (n + 1) => f x * g x) -
        (tensorPrefixMass PR (n + 1)).avg
          (fun x : NonemptyTensorPowerType Ω (n + 1) =>
            smoothedF x * smoothedG x)| ≤ ε / 2)
    {ηχUpper ζUpper ηχLower ζLower : ℝ}
    (hbudgetUpper :
      truncReplacementTransferError ηχUpper 0 0 ζUpper ≤ ε / 2)
    (hbudgetLower :
      truncReplacementTransferError ηχLower 0 0 ζLower ≤ ε / 2)
    (hupperProduct :
      |(tensorPrefixMass PR (n + 1)).avg
          (fun x : NonemptyTensorPowerType Ω (n + 1) =>
            smoothedF x * smoothedG x) -
          CompleteFiniteOrthonormalEnsemble.gaussianCoefficientTargetProduct
            ER (n + 1) (pairVector smoothedF smoothedG) ρ 0 1|
        ≤ ηχUpper)
    (hupperTrunc :
      CompleteFiniteOrthonormalEnsemble.gaussianCoefficientTargetPairTruncMean
        ER (n + 1) (pairVector smoothedF smoothedG) 0 1 ≤ ζUpper)
    (hlowerProduct :
      |(tensorPrefixMass PR (n + 1)).avg
          (fun x : NonemptyTensorPowerType Ω (n + 1) =>
            smoothedF x * (1 - smoothedG x)) -
          CompleteFiniteOrthonormalEnsemble.gaussianCoefficientTargetProduct
            ER (n + 1) (complementPairVector smoothedF smoothedG) ρ 0 1|
        ≤ ηχLower)
    (hlowerTrunc :
      CompleteFiniteOrthonormalEnsemble.gaussianCoefficientTargetPairTruncMean
        ER (n + 1) (complementPairVector smoothedF smoothedG) 0 1 ≤ ζLower) :
    CompleteSourceMISTTwoFunctionConclusion PR ρ ε f g := by
  let p := tensorPrefixMass PR (n + 1)
  let upperPair :
      NonemptyTensorPowerType Ω (n + 1) → Fin 2 → ℝ :=
    pairVector smoothedF smoothedG
  let lowerPair :
      NonemptyTensorPowerType Ω (n + 1) → Fin 2 → ℝ :=
    complementPairVector smoothedF smoothedG
  let Ntarget := gaussianCoeffTargetDim ((n + 1) + 1) m
  let targetFUpper :=
    CompleteFiniteOrthonormalEnsemble.gaussianCoefficientTargetCoord
      ER (n + 1) upperPair 0
  let targetGUpper :=
    CompleteFiniteOrthonormalEnsemble.gaussianCoefficientTargetCoord
      ER (n + 1) upperPair 1
  let targetFLower :=
    CompleteFiniteOrthonormalEnsemble.gaussianCoefficientTargetCoord
      ER (n + 1) lowerPair 0
  let targetCompGLower :=
    CompleteFiniteOrthonormalEnsemble.gaussianCoefficientTargetCoord
      ER (n + 1) lowerPair 1
  have Hupper :
      GaussianTargetPairRegular Ntarget targetFUpper targetGUpper := by
    simpa [Ntarget, targetFUpper, targetGUpper, upperPair] using
      CompleteFiniteOrthonormalEnsemble.gaussianCoefficientTargetPairRegular_coord
        ER (n + 1) upperPair 0 1
  have Hlower :
      GaussianTargetPairRegular Ntarget targetFLower targetCompGLower := by
    simpa [Ntarget, targetFLower, targetCompGLower, lowerPair] using
      CompleteFiniteOrthonormalEnsemble.gaussianCoefficientTargetPairRegular_coord
        ER (n + 1) lowerPair 0 1
  have hupperMeanF :
      |p.avg smoothedF - gaussianMean Ntarget targetFUpper| ≤ (0 : ℝ) := by
    have hmean :
        gaussianMean Ntarget targetFUpper = p.avg smoothedF := by
      simpa [p, Ntarget, targetFUpper, upperPair, pairVector] using
        Invariance.Mossel.CompleteFiniteOrthonormalEnsemble.gaussianMean_gaussianCoefficientTargetCoord_eq_source_avg
          ER (n + 1) upperPair 0
    rw [hmean]
    simp
  have hupperMeanG :
      |p.avg smoothedG - gaussianMean Ntarget targetGUpper| ≤ (0 : ℝ) := by
    have hmean :
        gaussianMean Ntarget targetGUpper = p.avg smoothedG := by
      simpa [p, Ntarget, targetGUpper, upperPair, pairVector] using
        Invariance.Mossel.CompleteFiniteOrthonormalEnsemble.gaussianMean_gaussianCoefficientTargetCoord_eq_source_avg
          ER (n + 1) upperPair 1
    rw [hmean]
    simp
  have hlowerMeanF :
      |p.avg smoothedF - gaussianMean Ntarget targetFLower| ≤ (0 : ℝ) := by
    have hmean :
        gaussianMean Ntarget targetFLower = p.avg smoothedF := by
      simpa [p, Ntarget, targetFLower, lowerPair, complementPairVector] using
        Invariance.Mossel.CompleteFiniteOrthonormalEnsemble.gaussianMean_gaussianCoefficientTargetCoord_eq_source_avg
          ER (n + 1) lowerPair 0
    rw [hmean]
    simp
  have hlowerMeanCompG :
      |p.avg (fun x : NonemptyTensorPowerType Ω (n + 1) => 1 - smoothedG x) -
          gaussianMean Ntarget targetCompGLower| ≤ (0 : ℝ) := by
    have hmean :
        gaussianMean Ntarget targetCompGLower =
          p.avg (fun x : NonemptyTensorPowerType Ω (n + 1) =>
            1 - smoothedG x) := by
      simpa [p, Ntarget, targetCompGLower, lowerPair, complementPairVector] using
        Invariance.Mossel.CompleteFiniteOrthonormalEnsemble.gaussianMean_gaussianCoefficientTargetCoord_eq_source_avg
          ER (n + 1) lowerPair 1
    rw [hmean]
    simp
  have hupperProduct' :
      |p.avg (fun x : NonemptyTensorPowerType Ω (n + 1) =>
            smoothedF x * smoothedG x) -
          gaussianClampedTargetProduct Ntarget ρ targetFUpper targetGUpper|
        ≤ ηχUpper := by
    simpa [p, Ntarget, targetFUpper, targetGUpper, upperPair,
      CompleteFiniteOrthonormalEnsemble.gaussianCoefficientTargetProduct] using
      hupperProduct
  have hupperTrunc' :
      gaussianPairTargetTruncMean Ntarget targetFUpper targetGUpper ≤ ζUpper := by
    simpa [Ntarget, targetFUpper, targetGUpper, upperPair,
      CompleteFiniteOrthonormalEnsemble.gaussianCoefficientTargetPairTruncMean] using
      hupperTrunc
  have hlowerProduct' :
      |p.avg (fun x : NonemptyTensorPowerType Ω (n + 1) =>
            smoothedF x * (1 - smoothedG x)) -
          gaussianClampedTargetProduct Ntarget ρ targetFLower targetCompGLower|
        ≤ ηχLower := by
    simpa [p, Ntarget, targetFLower, targetCompGLower, lowerPair,
      CompleteFiniteOrthonormalEnsemble.gaussianCoefficientTargetProduct] using
      hlowerProduct
  have hlowerTrunc' :
      gaussianPairTargetTruncMean Ntarget targetFLower targetCompGLower ≤ ζLower := by
    simpa [Ntarget, targetFLower, targetCompGLower, lowerPair,
      CompleteFiniteOrthonormalEnsemble.gaussianCoefficientTargetPairTruncMean] using
      hlowerTrunc
  have hresult :=
    twoFunctionTwoSided_of_smoothing_and_gaussianTargetTruncBounds
      p hρ f g smoothedF smoothedG
      targetFUpper targetGUpper targetFLower targetCompGLower
      hsmoothedF hsmoothedG hmeanF hmeanG Hupper Hlower hsmoothProduct
      (ηχUpper := ηχUpper)
      (ηFUpper := 0)
      (ηGUpper := 0)
      (ζUpper := ζUpper)
      (ηχLower := ηχLower)
      (ηFLower := 0)
      (ηCompGLower := 0)
      (ζLower := ζLower)
      hbudgetUpper hbudgetLower
      hupperProduct' hupperTrunc' hupperMeanF hupperMeanG
      hlowerProduct' hlowerTrunc' hlowerMeanF hlowerMeanCompG
  simpa [CompleteSourceMISTTwoFunctionConclusion, p] using hresult

/--
Power-law form of `twoFunctionTwoSided_of_smoothing_and_gaussianCoefficientTargets`: under the
same smoothing hypotheses, if the product errors are at most `Cχ τ^{cχ γ / K}` and the clamp
errors at most `Cζ τ^{cζ γ / K}` (for the upper and lower pairs, all constants positive, `τ, γ,
K > 0`) and `τ ≤ completeSourceMistTauThreshold ε γ K ...`, then the two-sided conclusion holds.
-/
theorem twoFunctionTwoSided_of_smoothing_and_gaussianCoefficientTargets_powerLaw
    (PR : ℕ → FiniteProbabilityMass Ω)
    (ER : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (PR i) m)
    {ρ ε τ γ K : ℝ}
    {cχUpper CχUpper cζUpper CζUpper cχLower CχLower cζLower CζLower : ℝ}
    (hρ : 0 < ρ ∧ ρ < 1)
    (hε : 0 < ε)
    (hτ : 0 < τ)
    (hγ : 0 < γ)
    (hK : 0 < K)
    (hcχUpper : 0 < cχUpper)
    (hCχUpper : 0 < CχUpper)
    (hcζUpper : 0 < cζUpper)
    (hCζUpper : 0 < CζUpper)
    (hcχLower : 0 < cχLower)
    (hCχLower : 0 < CχLower)
    (hcζLower : 0 < cζLower)
    (hCζLower : 0 < CζLower)
    (hτle :
      τ ≤
        completeSourceMistTauThreshold ε γ K
          cχUpper CχUpper cζUpper CζUpper
          cχLower CχLower cζLower CζLower)
    (f g smoothedF smoothedG :
      NonemptyTensorPowerType Ω (n + 1) → ℝ)
    (hsmoothedF :
      ∀ x : NonemptyTensorPowerType Ω (n + 1),
        0 ≤ smoothedF x ∧ smoothedF x ≤ 1)
    (hsmoothedG :
      ∀ x : NonemptyTensorPowerType Ω (n + 1),
        0 ≤ smoothedG x ∧ smoothedG x ≤ 1)
    (hmeanF :
      (tensorPrefixMass PR (n + 1)).avg smoothedF =
        (tensorPrefixMass PR (n + 1)).avg f)
    (hmeanG :
      (tensorPrefixMass PR (n + 1)).avg smoothedG =
        (tensorPrefixMass PR (n + 1)).avg g)
    (hsmoothProduct :
      |(tensorPrefixMass PR (n + 1)).avg
          (fun x : NonemptyTensorPowerType Ω (n + 1) => f x * g x) -
        (tensorPrefixMass PR (n + 1)).avg
          (fun x : NonemptyTensorPowerType Ω (n + 1) =>
            smoothedF x * smoothedG x)| ≤ ε / 2)
    (hupperProduct :
      |(tensorPrefixMass PR (n + 1)).avg
          (fun x : NonemptyTensorPowerType Ω (n + 1) =>
            smoothedF x * smoothedG x) -
          CompleteFiniteOrthonormalEnsemble.gaussianCoefficientTargetProduct
            ER (n + 1) (pairVector smoothedF smoothedG) ρ 0 1|
        ≤ CχUpper * τ ^ (cχUpper * γ / K))
    (hupperTrunc :
      CompleteFiniteOrthonormalEnsemble.gaussianCoefficientTargetPairTruncMean
        ER (n + 1) (pairVector smoothedF smoothedG) 0 1
          ≤ CζUpper * τ ^ (cζUpper * γ / K))
    (hlowerProduct :
      |(tensorPrefixMass PR (n + 1)).avg
          (fun x : NonemptyTensorPowerType Ω (n + 1) =>
            smoothedF x * (1 - smoothedG x)) -
          CompleteFiniteOrthonormalEnsemble.gaussianCoefficientTargetProduct
            ER (n + 1) (complementPairVector smoothedF smoothedG) ρ 0 1|
        ≤ CχLower * τ ^ (cχLower * γ / K))
    (hlowerTrunc :
      CompleteFiniteOrthonormalEnsemble.gaussianCoefficientTargetPairTruncMean
        ER (n + 1) (complementPairVector smoothedF smoothedG) 0 1
          ≤ CζLower * τ ^ (cζLower * γ / K)) :
    CompleteSourceMISTTwoFunctionConclusion PR ρ ε f g := by
  have hτnonneg : 0 ≤ τ := hτ.le
  have hthreshold :=
    completeSourceMistTauThreshold_spec
      (ε := ε) (γ := γ) (K := K)
      (cχUpper := cχUpper) (CχUpper := CχUpper)
      (cζUpper := cζUpper) (CζUpper := CζUpper)
      (cχLower := cχLower) (CχLower := CχLower)
      (cζLower := cζLower) (CζLower := CζLower)
      hε hCχUpper hCζUpper hCχLower hCζLower
  have hτχUpper :
      τ ≤ ((((ε / 2) / 2) / CχUpper) ^ (K / (cχUpper * γ))) :=
    hτle.trans hthreshold.2.2.1
  have hτζUpper :
      τ ≤ (((((ε / 2) / 8) ^ (2 : ℕ)) / CζUpper) ^
        (K / (cζUpper * γ))) :=
    hτle.trans hthreshold.2.2.2.1
  have hτχLower :
      τ ≤ ((((ε / 2) / 2) / CχLower) ^ (K / (cχLower * γ))) :=
    hτle.trans hthreshold.2.2.2.2.1
  have hτζLower :
      τ ≤ (((((ε / 2) / 8) ^ (2 : ℕ)) / CζLower) ^
        (K / (cζLower * γ))) :=
    hτle.trans hthreshold.2.2.2.2.2
  have hχUpperBudget :
      CχUpper * τ ^ (cχUpper * γ / K) ≤ (ε / 2) / 2 := by
    exact
      smoothedPowerLaw_error_le hcχUpper hCχUpper hγ hK (by positivity)
        hτnonneg hτχUpper
  have hζUpperBudget :
      CζUpper * τ ^ (cζUpper * γ / K) ≤ ((ε / 2) / 8) ^ (2 : ℕ) := by
    exact
      smoothedPowerLaw_error_le hcζUpper hCζUpper hγ hK (by positivity)
        hτnonneg hτζUpper
  have hχLowerBudget :
      CχLower * τ ^ (cχLower * γ / K) ≤ (ε / 2) / 2 := by
    exact
      smoothedPowerLaw_error_le hcχLower hCχLower hγ hK (by positivity)
        hτnonneg hτχLower
  have hζLowerBudget :
      CζLower * τ ^ (cζLower * γ / K) ≤ ((ε / 2) / 8) ^ (2 : ℕ) := by
    exact
      smoothedPowerLaw_error_le hcζLower hCζLower hγ hK (by positivity)
        hτnonneg hτζLower
  have hbudgetUpper :
      truncReplacementTransferError
          (CχUpper * τ ^ (cχUpper * γ / K)) 0 0
          (CζUpper * τ ^ (cζUpper * γ / K))
        ≤ ε / 2 := by
    exact
      truncReplacementTransferError_le_of_quadratic_zeta_budget
        (ε := ε / 2) (by positivity) hχUpperBudget
        (by positivity) (by positivity) hζUpperBudget
  have hbudgetLower :
      truncReplacementTransferError
          (CχLower * τ ^ (cχLower * γ / K)) 0 0
          (CζLower * τ ^ (cζLower * γ / K))
        ≤ ε / 2 := by
    exact
      truncReplacementTransferError_le_of_quadratic_zeta_budget
        (ε := ε / 2) (by positivity) hχLowerBudget
        (by positivity) (by positivity) hζLowerBudget
  exact
    twoFunctionTwoSided_of_smoothing_and_gaussianCoefficientTargets
      PR ER hρ f g smoothedF smoothedG
      hsmoothedF hsmoothedG hmeanF hmeanG hsmoothProduct
      (ηχUpper := CχUpper * τ ^ (cχUpper * γ / K))
      (ζUpper := CζUpper * τ ^ (cζUpper * γ / K))
      (ηχLower := CχLower * τ ^ (cχLower * γ / K))
      (ζLower := CζLower * τ ^ (cζLower * γ / K))
      hbudgetUpper hbudgetLower hupperProduct hupperTrunc
      hlowerProduct hlowerTrunc

end FiniteProbabilityMass

end

end Invariance.Mossel
