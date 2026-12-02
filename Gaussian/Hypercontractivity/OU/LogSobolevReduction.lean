import Gaussian.Hypercontractivity.Aeps.AnalyticReduction
import Gaussian.Entropy.Euclidean

/-!
# The square form of the Gaussian log-Sobolev inequality

The Euclidean Gaussian log-Sobolev inequality `Ent(g) ≤ ½ ∫ Γ(g)/g` for positive `C¹` functions
implies the square form `Ent(v²) ≤ 2 ∫ Γ(v)` used in the Gross–Nelson argument, by substituting
`g = v²` and using `Γ(v²) = 4 v² Γ(v)`.

`GaussianEuclideanLogSobolevEntropyForm` assumes no integrability and, with Bochner integrals, is
false as stated (see its docstring), so these results are conditional reductions. The
unconditional bounded estimate is `mooGaussianOUHypercontractiveSqrtTwo_of_bdd_exists_theorem`.
-/

namespace Gaussian

open MeasureTheory Gaussian Gaussian

noncomputable section

/-- The entropy form of the Euclidean Gaussian log-Sobolev inequality implies the square form
`Ent(v²) ≤ 2 ∫ |∇v|² dγ`. -/
theorem mooGaussianEuclideanLogSobolevSq_of_entropyForm
    (hls : GaussianEuclideanLogSobolevEntropyForm) :
    GaussianEuclideanLogSobolevSq := by
  intro n v hv_pos hv_smooth
  have hvsq_pos : ∀ x, 0 < v x ^ (2 : ℝ) := by
    intro x
    exact Real.rpow_pos_of_pos (hv_pos x) _
  have hvsq_smooth : ContDiff ℝ 1 (fun x : Gaussian.GaussianSpaceEuc n => v x ^ (2 : ℝ)) := by
    have hpow : ContDiff ℝ 1 (fun y : ℝ => y ^ (2 : ℝ)) := by
      simpa using Real.contDiff_rpow_const_of_le (n := 1) (show ((1 : ℕ) : ℝ) ≤ (2 : ℝ) by norm_num)
    exact hpow.comp hv_smooth
  have hbase :=
    hls (n := n) (fun x : Gaussian.GaussianSpaceEuc n => v x ^ (2 : ℝ)) hvsq_pos hvsq_smooth
  refine hbase.trans_eq ?_
  calc
    ∫ x, (1 / 2 : ℝ) * (Gaussian.carreduChampSelfEuc (fun y : Gaussian.GaussianSpaceEuc n => v y ^ (2 : ℝ)) x /
        (v x ^ (2 : ℝ))) ∂Gaussian.gaussianMeasureEuc n
      =
        ∫ x, (2 : ℝ) * Gaussian.carreduChampSelfEuc v x ∂Gaussian.gaussianMeasureEuc n := by
          refine MeasureTheory.integral_congr_ae ?_
          filter_upwards with x
          have hΓ :=
            carreduChampSelfEuc_rpow_comp
              (u := v) (q := (4 : ℝ))
              (hq := by norm_num) hv_smooth hv_pos x
          have hv2_ne : v x ^ (2 : ℝ) ≠ 0 := (hvsq_pos x).ne'
          calc
            (1 / 2 : ℝ) *
                (Gaussian.carreduChampSelfEuc (fun y : Gaussian.GaussianSpaceEuc n => v y ^ (2 : ℝ)) x /
                  (v x ^ (2 : ℝ)))
              =
                (1 / 2 : ℝ) *
                  (((2 : ℝ) ^ 2) * v x ^ ((4 : ℝ) - 2) * Gaussian.carreduChampSelfEuc v x /
                    (v x ^ (2 : ℝ))) := by
                      rw [show (fun y : Gaussian.GaussianSpaceEuc n => v y ^ (2 : ℝ)) =
                          fun y : Gaussian.GaussianSpaceEuc n => v y ^ ((4 : ℝ) / 2) by
                            funext y
                            rw [show ((4 : ℝ) / 2) = (2 : ℝ) by norm_num]]
                      rw [hΓ]
                      ring_nf
            _ = 2 * Gaussian.carreduChampSelfEuc v x := by
                  have hvsq : ((4 : ℝ) - 2) = (2 : ℝ) := by norm_num
                  calc
                    (1 / 2 : ℝ) *
                        (((2 : ℝ) ^ 2) * v x ^ ((4 : ℝ) - 2) * Gaussian.carreduChampSelfEuc v x /
                          (v x ^ (2 : ℝ)))
                        = (1 / 2 : ℝ) *
                            (((2 : ℝ) ^ 2) * v x ^ (2 : ℝ) * Gaussian.carreduChampSelfEuc v x /
                              (v x ^ (2 : ℝ))) := by simp [hvsq]
                    _ = (1 / 2 : ℝ) *
                          (((2 : ℝ) ^ 2) * Gaussian.carreduChampSelfEuc v x) := by
                            rw [div_eq_mul_inv]
                            ring_nf
                            calc
                              v x ^ (2 : ℝ) * Gaussian.carreduChampSelfEuc v x * (v x ^ (2 : ℝ))⁻¹ *
                                  (2 : ℝ)
                                  =
                                  Gaussian.carreduChampSelfEuc v x *
                                    (v x ^ (2 : ℝ) * (v x ^ (2 : ℝ))⁻¹) * (2 : ℝ) := by ring
                              _ = Gaussian.carreduChampSelfEuc v x * 1 * (2 : ℝ) := by
                                    rw [mul_inv_cancel₀ hv2_ne]
                              _ = Gaussian.carreduChampSelfEuc v x * (2 : ℝ) := by ring
                    _ = 2 * Gaussian.carreduChampSelfEuc v x := by ring
    _ = 2 * ∫ x, Gaussian.carreduChampSelfEuc v x ∂Gaussian.gaussianMeasureEuc n := by
          rw [MeasureTheory.integral_const_mul]

end

end Gaussian
