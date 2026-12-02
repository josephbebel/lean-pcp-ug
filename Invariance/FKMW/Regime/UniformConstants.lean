import Invariance.FKMW.Regime.CubeGaussConstants
import Invariance.FKMW.SmoothError.Main.ContributionBoundK120
open Finset

/-!
# Explicit constant for the Gaussian–slice comparison

This file defines the explicit constant `CpPaperGaussian p` in the invariance theorem of
Filmus–Kindler–Mossel–Wimmer for the comparison between the slice and the Gaussian measure: under
the assumptions of the theorem, the error for a `C`-Lipschitz test function is at most
`CpPaperGaussian p · C · δ`. Together with `CpPaperCubeGauss p` (cube versus Gaussian), it gives
the constant of the cube–slice comparison.

The constant is a sum of four coefficients collected from the error terms that the proof bounds
by multiples of `C · δ` (see `Invariance.FKMW.SmoothError.Main.DeltaAbsorbK120`). It depends
only on `p` and on integrals of the fixed mollifier kernel, so it is uniform in `f`, `n` and `δ`.
The file also proves its nonnegativity and its symmetry under `p ↦ 1 - p`.
-/

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

section

section

open CubeGaussian LipschitzSmoothApprox1D

/-! ### Smooth-error symmetry helpers -/

lemma enSmoothMainPref_one_sub (p : ℝ) :
    enSmoothMainPref (1 - p) = enSmoothMainPref p := by
  have hpvar : (1 - p) * (1 - (1 - p)) = p * (1 - p) := by ring
  unfold enSmoothMainPref
  rw [hpvar]

lemma pLikeKernelConst_one_sub (p : ℝ) :
    pLikeKernelConst (1 - p) = pLikeKernelConst p := by
  have hpvar : (1 - p) * (1 - (1 - p)) = p * (1 - p) := by ring
  unfold pLikeKernelConst
  rw [hpvar]

lemma sigmaKernelA_one_sub (p : ℝ) :
    sigmaKernelA (1 - p) = sigmaKernelA p := by
  have hpvar : (1 - p) * (1 - (1 - p)) = p * (1 - p) := by ring
  unfold sigmaKernelA berryEsseenKernelConst
  rw [hpvar]

/-! ### The Gaussian–slice constant -/

/-- The coefficient `2√(80e)` of the rate term. -/
noncomputable def CpPaperGaussian_coeffRate : ℝ :=
  (2 : ℝ) * Real.sqrt (80 * Real.exp 1)

/-- The coefficient `1` of the cutoff-width term. -/
noncomputable def CpPaperGaussian_coeffSigma : ℝ :=
  (1 : ℝ)

/-- The coefficient of the smooth-invariance error term: `enSmoothMainSplitPaperBoundTerm p C δ`
equals `CpPaperGaussian_coeffEnSmooth p · C · δ` (`enSmoothMainSplitPaperBoundTerm_eq`). It is
built from `enSmoothMainPref p`, `p(1-p)` and the `L¹` norms of the first three derivatives of
the mollifier kernel of index `0`. -/
noncomputable def CpPaperGaussian_coeffEnSmooth (p : ℝ) : ℝ :=
  (192 : ℝ) *
    (Real.sqrt (enSmoothMainPref p) *
          (Real.sqrt ((130 : ℝ) ^ (3 : ℕ) * (∫ t : ℝ, |iteratedDeriv 3 (mollifierKernel 0) t|)) *
                (Real.sqrt (10 / paperPVariance p)) *
                  (((20 / paperPVariance p) ^ ((1 : ℝ) / 4)) +
                    ((40 / paperPVariance p) ^ ((1 : ℝ) / 4))) +
            Real.sqrt
                ((3 : ℝ) *
                  (((130 : ℝ) ^ (2 : ℕ) * (∫ t : ℝ, |iteratedDeriv 2 (mollifierKernel 0) t|)) *
                    (130 : ℝ) * (∫ t : ℝ, |deriv (mollifierKernel 0) t|))) *
              Real.sqrt (10 / paperPVariance p) +
            Real.sqrt
                ((3 : ℝ) *
                  (((130 : ℝ) * (∫ t : ℝ, |deriv (mollifierKernel 0) t|)) *
                    (130 : ℝ) ^ (2 : ℕ) * (∫ t : ℝ, |iteratedDeriv 2 (mollifierKernel 0) t|))) *
              Real.sqrt (10 / paperPVariance p) +
            Real.sqrt ((130 : ℝ) ^ (3 : ℕ) * (∫ t : ℝ, |iteratedDeriv 3 (mollifierKernel 0) t|))) +
      ((2 : ℝ) ^ ((1 : ℝ) / 5)) / 8)

/-- The coefficient `64 (27 A + 2)` of the last error term, with `A = sigmaKernelA p`. -/
noncomputable def CpPaperGaussian_coeffLast (p : ℝ) : ℝ :=
  (64 : ℝ) * ((27 : ℝ) * sigmaKernelA p + 2)

/-- The Gaussian–slice constant: the sum of the four coefficients `CpPaperGaussian_coeffRate`,
`CpPaperGaussian_coeffSigma`, `CpPaperGaussian_coeffEnSmooth p` and
`CpPaperGaussian_coeffLast p`. -/
noncomputable def CpPaperGaussian (p : ℝ) : ℝ :=
  CpPaperGaussian_coeffRate + CpPaperGaussian_coeffSigma +
    CpPaperGaussian_coeffEnSmooth p + CpPaperGaussian_coeffLast p

lemma enSmoothMainSplitPaperBoundTerm_eq
    (p C δ : ℝ) :
    enSmoothMainSplitPaperBoundTerm p C δ = CpPaperGaussian_coeffEnSmooth p * C * δ := by
  dsimp [enSmoothMainSplitPaperBoundTerm, enSmoothMainSplitPaperBoundMain,
    CpPaperGaussian_coeffEnSmooth, paperPVariance, enSmoothTailDeltaK120Term]
  ring_nf

lemma CpPaperGaussian_nonneg {p : ℝ} (hp_pos : 0 < p) (hp_lt_one : p < 1) :
    0 ≤ CpPaperGaussian p := by
  dsimp [CpPaperGaussian, CpPaperGaussian_coeffRate, CpPaperGaussian_coeffSigma,
    CpPaperGaussian_coeffEnSmooth, CpPaperGaussian_coeffLast]
  have hpVar_nonneg : 0 ≤ paperPVariance p :=
    paperPVariance_nonneg hp_pos hp_lt_one
  have hI1_nonneg : 0 ≤ (∫ t : ℝ, |deriv (mollifierKernel 0) t|) :=
    MeasureTheory.integral_nonneg (fun _t => abs_nonneg _)
  have hI2_nonneg : 0 ≤ (∫ t : ℝ, |iteratedDeriv 2 (mollifierKernel 0) t|) :=
    MeasureTheory.integral_nonneg (fun _t => abs_nonneg _)
  have hI3_nonneg : 0 ≤ (∫ t : ℝ, |iteratedDeriv 3 (mollifierKernel 0) t|) :=
    MeasureTheory.integral_nonneg (fun _t => abs_nonneg _)
  have hI3'_nonneg :
      0 ≤ (∫ t : ℝ, |iteratedDeriv 3 (LipschitzSmoothApprox1D.mollifierKernel 0) t|) :=
    MeasureTheory.integral_nonneg (fun _t => abs_nonneg _)
  have hp_fac_nonneg : 0 ≤ (1 / Real.sqrt (p * (1 - p)) : ℝ) + 3 := by
    have hraw : 0 ≤ p * (1 - p) := by
      simpa [paperPVariance] using hpVar_nonneg
    have : 0 ≤ (1 / Real.sqrt (p * (1 - p)) : ℝ) := by positivity [hraw]
    exact add_nonneg this (by norm_num)
  positivity [hpVar_nonneg, hI1_nonneg, hI2_nonneg, hI3_nonneg, hI3'_nonneg, hp_fac_nonneg]

lemma CpPaperGaussian_coeffEnSmooth_one_sub (p : ℝ) :
    CpPaperGaussian_coeffEnSmooth (1 - p) = CpPaperGaussian_coeffEnSmooth p := by
  dsimp [CpPaperGaussian_coeffEnSmooth]
  rw [enSmoothMainPref_one_sub]
  simp [paperPVariance_one_sub]

lemma CpPaperGaussian_coeffLast_one_sub (p : ℝ) :
    CpPaperGaussian_coeffLast (1 - p) = CpPaperGaussian_coeffLast p := by
  change (64 : ℝ) * ((27 : ℝ) * sigmaKernelA (1 - p) + 2) =
    (64 : ℝ) * ((27 : ℝ) * sigmaKernelA p + 2)
  rw [sigmaKernelA_one_sub]

lemma CpPaperGaussian_one_sub (p : ℝ) :
    CpPaperGaussian (1 - p) = CpPaperGaussian p := by
  simp [CpPaperGaussian, CpPaperGaussian_coeffEnSmooth_one_sub,
    CpPaperGaussian_coeffLast_one_sub]

end

end

end

end Invariance.FKMW
