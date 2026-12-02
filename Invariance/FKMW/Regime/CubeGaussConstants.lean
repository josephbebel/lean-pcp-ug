import Invariance.FKMW.Regime.PaperPVariance
import Invariance.FKMW.Lipschitz.Mollify
import Mathlib.Tactic
open Finset

/-!
# Explicit constant for the cube–Gaussian comparison

This file defines the explicit constant `CpPaperCubeGauss p` in the comparison between the
`p`-biased cube and the Gaussian measure for Lipschitz test functions, as used in the
invariance theorem of Filmus–Kindler–Mossel–Wimmer (the error is at most
`CpPaperCubeGauss p · C · δ` for a `C`-Lipschitz test function), and proves that it is
nonnegative and symmetric under `p ↦ 1 - p`. It depends only on the variance factor
`paperPVariance p = p(1-p)` and on a mollifier-kernel integral.
-/

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

section

section

/-! ### The cube–Gaussian constant -/

/-- The numerical constant `max(1, 130³ · I₀ / 6)`, where `I₀ = ∫ |χ₀'''|` is the `L¹` norm of the
third derivative of the mollifier kernel of index `0`. -/
noncomputable def CpPaperCubeGauss_K3const : ℝ :=
  let I0 : ℝ := ∫ t : ℝ, |iteratedDeriv 3 (LipschitzSmoothApprox1D.mollifierKernel 0) t|
  let K3coeff : ℝ := ((130 : ℝ) ^ (3 : ℕ)) * I0 / 6
  max 1 K3coeff

/-- The constant `K₃ · (1/√v + 3) · √(60/v) · (10/v)` with `v = p(1-p)` and
`K₃ = CpPaperCubeGauss_K3const`. -/
noncomputable def CpPaperCubeGauss_Aconst (p : ℝ) : ℝ :=
  CpPaperCubeGauss_K3const * ((1 / Real.sqrt (paperPVariance p)) + 3) *
    (Real.sqrt (60 / paperPVariance p) * (10 / paperPVariance p))

/-- The cube–Gaussian constant `C_p = 1/64 + A + 6√A`, with `A = CpPaperCubeGauss_Aconst p`. -/
noncomputable def CpPaperCubeGauss (p : ℝ) : ℝ :=
  (1 / 64 : ℝ) + CpPaperCubeGauss_Aconst p + (6 : ℝ) * Real.sqrt (CpPaperCubeGauss_Aconst p)

lemma CpPaperCubeGauss_K3const_nonneg : 0 ≤ CpPaperCubeGauss_K3const := by
  dsimp [CpPaperCubeGauss_K3const]
  positivity

lemma CpPaperCubeGauss_Aconst_nonneg {p : ℝ} (hp_pos : 0 < p) (hp_lt_one : p < 1) :
    0 ≤ CpPaperCubeGauss_Aconst p := by
  dsimp [CpPaperCubeGauss_Aconst]
  have h0 : 0 ≤ CpPaperCubeGauss_K3const := CpPaperCubeGauss_K3const_nonneg
  have hpVar_pos : 0 < paperPVariance p := paperPVariance_pos hp_pos hp_lt_one
  have hpVar_nonneg : 0 ≤ paperPVariance p := le_of_lt hpVar_pos
  have h1' : 0 ≤ (1 / Real.sqrt (paperPVariance p) : ℝ) + 3 := by
    have : 0 ≤ (1 / Real.sqrt (paperPVariance p) : ℝ) := by positivity [hpVar_nonneg]
    exact add_nonneg this (by norm_num)
  have h2 : 0 ≤ Real.sqrt (60 / paperPVariance p : ℝ) := by positivity [hpVar_nonneg]
  have h3 : 0 ≤ (10 / paperPVariance p : ℝ) := by
    have : 0 < (10 / paperPVariance p : ℝ) := div_pos (by norm_num) hpVar_pos
    exact le_of_lt this
  have h23' : 0 ≤ Real.sqrt (60 / paperPVariance p : ℝ) * (10 / paperPVariance p : ℝ) :=
    mul_nonneg h2 h3
  exact mul_nonneg (mul_nonneg h0 h1') h23'

lemma CpPaperCubeGauss_nonneg {p : ℝ} (hp_pos : 0 < p) (hp_lt_one : p < 1) :
    0 ≤ CpPaperCubeGauss p := by
  dsimp [CpPaperCubeGauss]
  have h1 : 0 ≤ (1 / 64 : ℝ) := by norm_num
  have h2 : 0 ≤ CpPaperCubeGauss_Aconst p := CpPaperCubeGauss_Aconst_nonneg (p := p) hp_pos hp_lt_one
  have h3 : 0 ≤ (6 : ℝ) * Real.sqrt (CpPaperCubeGauss_Aconst p) :=
    mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  exact add_nonneg (add_nonneg h1 h2) h3

lemma CpPaperCubeGauss_Aconst_one_sub (p : ℝ) :
    CpPaperCubeGauss_Aconst (1 - p) = CpPaperCubeGauss_Aconst p := by
  dsimp [CpPaperCubeGauss_Aconst]
  simp [paperPVariance_one_sub]

lemma CpPaperCubeGauss_one_sub (p : ℝ) :
    CpPaperCubeGauss (1 - p) = CpPaperCubeGauss p := by
  simp [CpPaperCubeGauss, CpPaperCubeGauss_Aconst_one_sub]

end

end

end

end Invariance.FKMW
