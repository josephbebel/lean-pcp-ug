import Invariance.FKMW.ParameterChoice.ChooseKDen

/-!
# Explicit-`Ed` invariance bound: replacing `Ed` at `kDen = kDenOf n σ`

The algebraic step behind `Invariance.FKMW.ExplicitDenominator.ChooseKDen.Basic`: in a bound whose
denominator error is `Ed = Ed_triBump_SBool n p σ (kDenOf n σ)`, `Ed` is replaced by its explicit
upper bound from `Ed_triBump_SBool_le_of_kDenOf`.
-/

open Finset

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

section

section
open Slice

/-- If the slice-versus-Gaussian difference is bounded by
`mixture + (EnBoundCentered + |gaussianMeanP (centeredAtZero ψ ∘ f̃)| · Ed) / (σ/32)` for
`Ed = Ed_triBump_SBool n p σ (kDenOf n σ)`, then the same holds with `Ed` replaced by
`27 (A/√n) x³ + 2 (1/σ)(1/x)`, `x = xDenOf n σ`. -/
lemma abs_gaussianMeanP_sub_sliceAvg_le_of_cutoff_bounds_lipschitz_sliceInfluence_noPsi0_kFromSigma_explicitEd_chooseM_kDenOf_core
    {n r : ℕ}
    (hn_pos : 0 < n)
    (f : Slice n r → ℝ)
    (d : ℕ)
    (p : ℝ)
    (ψ : ℝ → ℝ) (C : ℝ)
    (σ : ℝ) (hσ_pos : 0 < σ) (hσ_le_one : σ ≤ 1)
    (EnBoundCentered : ℝ)
    (hbase :
      ∃ Ed : ℝ,
        Ed = Ed_triBump_SBool n p σ (kDenOf n σ) ∧
        |gaussianMeanP n p (fun x => ψ (harmonicExtension (n := n) (r := r) f x)) -
            sliceAvgBool n r (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x))| ≤
          σ * StandardizedWeight.s n p *
              (C *
                Real.sqrt ((4 / n) * ((plikeScalarFactor n p d * d / (p * (1 - p))) *
                  ((1 + 4 * (d ^ 2 : ℝ) / (p * (1 - p) * n)) * 2)))) +
            (EnBoundCentered +
                |gaussianMeanP n p (fun x =>
                    centeredAtZero ψ (harmonicExtension (n := n) (r := r) f x))| * Ed) /
              (σ / 32)) :
    |gaussianMeanP n p (fun x => ψ (harmonicExtension (n := n) (r := r) f x)) -
        sliceAvgBool n r (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x))| ≤
      σ * StandardizedWeight.s n p *
          (C *
            Real.sqrt ((4 / n) * ((plikeScalarFactor n p d * d / (p * (1 - p))) *
              ((1 + 4 * (d ^ 2 : ℝ) / (p * (1 - p) * n)) * 2)))) +
        (EnBoundCentered +
            |gaussianMeanP n p (fun x =>
                centeredAtZero ψ (harmonicExtension (n := n) (r := r) f x))| *
              ((27 : ℝ) *
                  (((∫ t : ℝ,
                        |iteratedDeriv 3 (LipschitzSmoothApprox1D.mollifierKernel 0) t|) / 6) *
                    ((1 / Real.sqrt (p * (1 - p))) + 3) / Real.sqrt (n : ℝ)) *
                    (xDenOf n σ) ^ (3 : ℕ) +
                2 * ((1 / σ) * ((1 : ℝ) / xDenOf n σ)))) /
          (σ / 32) := by
  classical
  rcases hbase with ⟨Ed, hEd, hbound⟩
  have hEd_le :
      Ed ≤
        (27 : ℝ) *
            (((∫ t : ℝ,
                    |iteratedDeriv 3 (LipschitzSmoothApprox1D.mollifierKernel 0) t|) / 6) *
              ((1 / Real.sqrt (p * (1 - p))) + 3) / Real.sqrt (n : ℝ)) *
              (xDenOf n σ) ^ (3 : ℕ) +
          2 * ((1 / σ) * ((1 : ℝ) / xDenOf n σ)) := by
    have h :=
      Ed_triBump_SBool_le_of_kDenOf
        (n := n) (p := p) (σ := σ)
        (hn_pos := hn_pos) (hσ_pos := hσ_pos) (hσ_le_one := hσ_le_one)
    simpa [hEd] using h
  have hσ32_nonneg : 0 ≤ (σ / 32 : ℝ) := by
    nlinarith [hσ_pos]
  have h' :
      (EnBoundCentered +
            |gaussianMeanP n p (fun x =>
                centeredAtZero ψ (harmonicExtension (n := n) (r := r) f x))| * Ed) /
          (σ / 32)
        ≤
        (EnBoundCentered +
            |gaussianMeanP n p (fun x =>
                centeredAtZero ψ (harmonicExtension (n := n) (r := r) f x))| *
              ((27 : ℝ) *
                    (((∫ t : ℝ,
                          |iteratedDeriv 3 (LipschitzSmoothApprox1D.mollifierKernel 0) t|) / 6) *
                      ((1 / Real.sqrt (p * (1 - p))) + 3) / Real.sqrt (n : ℝ)) *
                      (xDenOf n σ) ^ (3 : ℕ) +
                  2 * ((1 / σ) * ((1 : ℝ) / xDenOf n σ)))) /
          (σ / 32) := by
    refine div_le_div_of_nonneg_right ?_ hσ32_nonneg
    gcongr
  refine le_trans hbound ?_
  have hsum :=
    add_le_add_left h'
      (σ * StandardizedWeight.s n p *
        (C *
          Real.sqrt ((4 / n) * ((plikeScalarFactor n p d * d / (p * (1 - p))) *
            ((1 + 4 * (d ^ 2 : ℝ) / (p * (1 - p) * n)) * 2)))))
  simpa [add_assoc, add_left_comm, add_comm] using hsum

end

end

end

end Invariance.FKMW
