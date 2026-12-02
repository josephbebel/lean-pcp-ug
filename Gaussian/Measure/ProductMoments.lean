import Gaussian.BakryLedoux.Growth.Integrability
import Gaussian.BakryLedoux.AffineTransport
import Gaussian.BakryLedoux.OUDifferentiation
import Gaussian.BakryLedoux.Growth.OUDeriv
import Gaussian.OU.KernelDensity.Basic

/-!
# Gaussian moments on a split product space

Splitting `Fin (n + 1) → ℝ` as `ℝ × (Fin n → ℝ)` (first coordinate and the rest), this file shows
that `1 + ‖p‖ ^ m` is integrable for the product measure `gaussianReal 0 1 ⊗ coordinateGaussian n`
for every `m ≥ 0`.
-/

namespace Gaussian

open _root_.MeasureTheory Gaussian

noncomputable section

/-- Splitting off the first coordinate does not increase the sup norm. -/
lemma norm_piFinSuccAbove_zero_le
    {n : ℕ} (z : Fin (n + 1) → ℝ) :
    ‖(MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0 z :
        ℝ × (Fin n → ℝ))‖ ≤ ‖z‖ := by
  rw [Prod.norm_def, Pi.norm_def]
  apply max_le
  · simpa [Gaussian.Regularization.piFinSuccAbove_zero_fst] using (norm_le_pi_norm z 0)
  · have hsup :
        Finset.univ.sup (fun j : Fin n =>
          ‖((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0 z).2 j)‖₊) ≤ ‖z‖₊ := by
      refine Finset.sup_le ?_
      intro j _
      have hj :
          ‖((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0 z).2 j)‖ ≤
            ‖z‖ := by
        simpa [Gaussian.Regularization.piFinSuccAbove_zero_snd, Fin.tail] using
          (norm_le_pi_norm z (Fin.succ j))
      exact_mod_cast hj
    exact_mod_cast hsup

/-- For `m ≥ 0`, the function `1 + ‖p‖ ^ m` is integrable for the product of the standard
Gaussian on `ℝ` and the standard Gaussian on `Fin n → ℝ`. -/
theorem integrable_one_add_prodNorm_rpow_productGaussian
    {n : ℕ} {m : ℝ} (hm : 0 ≤ m) :
    Integrable (fun p : ℝ × (Fin n → ℝ) => 1 + ‖p‖ ^ m)
      ((ProbabilityTheory.gaussianReal 0 1).prod (Gaussian.coordinateGaussian n)) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
  have hμ :
      MeasurePreserving e (Gaussian.coordinateGaussian (n + 1))
        ((ProbabilityTheory.gaussianReal 0 1).prod (Gaussian.coordinateGaussian n)) := by
    simpa [Gaussian.coordinateGaussian, e] using
      (MeasureTheory.measurePreserving_piFinSuccAbove
        (μ := fun _ : Fin (n + 1) => ProbabilityTheory.gaussianReal 0 1) 0)
  have hbase :
      Integrable (fun z : Fin (n + 1) → ℝ => 1 + ‖z‖ ^ m)
        (Gaussian.coordinateGaussian (n + 1)) :=
    Gaussian.gaussian_expectation_one_add_norm_rpow_finite' hm
  have hcomp :
      Integrable (fun z : Fin (n + 1) → ℝ => 1 + ‖e z‖ ^ m)
        (Gaussian.coordinateGaussian (n + 1)) := by
    refine Integrable.mono' hbase ?_ ?_
    · exact (by fun_prop : Measurable fun z : Fin (n + 1) → ℝ => 1 + ‖e z‖ ^ m).aestronglyMeasurable
    · filter_upwards with z
      have hnorm : ‖e z‖ ≤ ‖z‖ := norm_piFinSuccAbove_zero_le z
      have hrpow : ‖e z‖ ^ m ≤ ‖z‖ ^ m :=
        Real.rpow_le_rpow (norm_nonneg _) hnorm hm
      have hnonneg : 0 ≤ 1 + ‖e z‖ ^ m := by
        positivity
      rw [Real.norm_of_nonneg hnonneg]
      linarith
  exact (hμ.integrable_comp_emb e.measurableEmbedding).1 hcomp

end

end Gaussian
