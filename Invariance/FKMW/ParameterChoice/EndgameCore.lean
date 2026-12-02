import Invariance.FKMW.Lipschitz.GaussianMeanBound
import Invariance.FKMW.Cutoff.StandardizedWeight

/-!
# Gaussian mean bound: the algebraic step

The algebraic step behind `Invariance.FKMW.ParameterChoice.Endgame`: for a `C`-Lipschitz `ψ`, the
term `|gaussianMeanP n p (centeredAtZero ψ (harmonicExtension f))|` in an invariance bound may be
replaced by `C * sqrt(E[(harmonicExtension f)^2])`
(`abs_gaussianMeanP_centeredAtZero_le_lipschitz_mul_sqrt_gaussianMeanP_sq`).
-/

open Finset

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

section

section
open Slice

/-- If the difference of the Gaussian and slice means of `ψ ∘ f` is at most
`main + EnBoundCentered / (σ/32) + |E_𝒢[ψ(f) - ψ(0)]|`, then it is at most
`main + EnBoundCentered / (σ/32) + C * sqrt (E_𝒢[f²])`, for `C`-Lipschitz `ψ`. -/
lemma abs_gaussianMeanP_sub_sliceAvg_le_of_cutoff_bounds_lipschitz_sliceInfluence_noPsi0_kFromSigma_noEd_gaussianMeanBound_core
    {n r : ℕ}
    (f : Slice n r → ℝ)
    (p : ℝ)
    (ψ : ℝ → ℝ)
    (σ : ℝ) (d : ℕ)
    (C : ℝ) (hC_pos : 0 < C) (hψ_lip : LipschitzWith ⟨C, le_of_lt hC_pos⟩ ψ)
    (EnBoundCentered : ℝ)
    (hbase :
      |gaussianMeanP n p (fun x => ψ (harmonicExtension (n := n) (r := r) f x)) -
          sliceAvgBool n r (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x))| ≤
        σ * StandardizedWeight.s n p *
            (C *
              Real.sqrt ((4 / n) * ((plikeScalarFactor n p d * d / (p * (1 - p))) *
                ((1 + 4 * (d ^ 2 : ℝ) / (p * (1 - p) * n)) * 2)))) +
          (EnBoundCentered / (σ / 32)) +
            |gaussianMeanP n p (fun x =>
                centeredAtZero ψ (harmonicExtension (n := n) (r := r) f x))|) :
    |gaussianMeanP n p (fun x => ψ (harmonicExtension (n := n) (r := r) f x)) -
        sliceAvgBool n r (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x))| ≤
      σ * StandardizedWeight.s n p *
          (C *
            Real.sqrt ((4 / n) * ((plikeScalarFactor n p d * d / (p * (1 - p))) *
              ((1 + 4 * (d ^ 2 : ℝ) / (p * (1 - p) * n)) * 2)))) +
        (EnBoundCentered / (σ / 32)) +
          (C * Real.sqrt
            (gaussianMeanP n p (fun x =>
              (harmonicExtension (n := n) (r := r) f x) ^ (2 : ℕ)))) := by
  let Cnn : NNReal := ⟨C, le_of_lt hC_pos⟩
  have hmean :
      |gaussianMeanP n p (fun x =>
          centeredAtZero ψ (harmonicExtension (n := n) (r := r) f x))| ≤
        C * Real.sqrt (gaussianMeanP n p (fun x =>
          (harmonicExtension (n := n) (r := r) f x) ^ (2 : ℕ))) := by
    exact
      (abs_gaussianMeanP_centeredAtZero_le_lipschitz_mul_sqrt_gaussianMeanP_sq
        (n := n) (r := r) (f := f) (p := p) (ψ := ψ) (C := Cnn) hψ_lip)
  refine le_trans hbase ?_
  simpa [add_assoc, add_comm, add_left_comm] using add_le_add_left hmean
    (σ * StandardizedWeight.s n p *
      (C *
        Real.sqrt ((4 / n) * ((plikeScalarFactor n p d * d / (p * (1 - p))) *
          ((1 + 4 * (d ^ 2 : ℝ) / (p * (1 - p) * n)) * 2)))) +
      (EnBoundCentered / (σ / 32)))

end

end

end

end Invariance.FKMW
