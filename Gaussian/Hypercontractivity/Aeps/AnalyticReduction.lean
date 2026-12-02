import Gaussian.Hypercontractivity.Aeps.SmoothReduction
import Gaussian.Entropy.Euclidean
import Gaussian.Hypercontractivity.Gross.Euclidean
import Gaussian.BakryLedoux.Leibniz
import Gaussian.BakryLedoux.Growth.Integrability
import Gaussian.BakryLedoux.AffineTransport
import Gaussian.BakryLedoux.OUDifferentiation
import Gaussian.BakryLedoux.Growth.OUDeriv
import Gaussian.Isoperimetry.Euclidean.OU
import Gaussian.Isoperimetry.Euclidean.OUContinuity
import Gaussian.BakryLedoux.Growth.Quantile
import Gaussian.BakryLedoux.WeightedQuantile
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Analytic inputs for the smooth `A_ε` step

In Gross's proof of Gaussian hypercontractivity one studies
`A_ε(t) = E[(P_t f + ε)^{q(t)}]` with `q(t) = 1 + e^{2t}`. This file reduces the smooth-input
version of the local step to two analytic facts:

1. a differentiation-under-the-integral (Leibniz) statement gives the raw derivative formula for
   `A_ε` (`mooGaussianAεSmoothRawDerivativeStep_of_integralLeibniz`);
2. the Gaussian log-Sobolev inequality on Euclidean space, applied to `v = u^(q/2)`, gives the
   smooth entropy bound `Ent(u^q) ≤ (q²/2) ∫ u^(q-2) Γ(u) dγ`
   (`mooGaussianAεSmoothLogSobolevStep_of_euclideanLogSobolevSq`).
-/

namespace Gaussian

open MeasureTheory Gaussian Gaussian

noncomputable section

variable {T : ℝ}

lemma gaussianUεEuc_contDiff_one_of_smoothInput
    {n : ℕ} {f : (Fin n → ℝ) → ℝ} {ε t : ℝ}
    (hsmooth : MooGaussianAεSmoothInput n f) :
    ContDiff ℝ 1 (gaussianUεEuc n f ε t) := by
  have hf_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ y, ‖f y‖ ≤ C * (1 + ‖y‖ ^ m) := by
    refine ⟨1, 0, by norm_num, by norm_num, fun y => ?_⟩
    have hy := hsmooth.range y
    have hnorm : ‖f y‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg hy.1]
      linarith
    have hpow : ‖y‖ ^ (0 : ℝ) = 1 := by simp
    rw [hpow]
    nlinarith
  have hPt_c2 : ContDiff ℝ 2 (ornsteinUhlenbeck' n t f) :=
    ornsteinUhlenbeck'_contDiff f t hsmooth.smooth hf_growth hsmooth.grad_growth
      hsmooth.hess_growth
  have hPt_c1 : ContDiff ℝ 1 (ornsteinUhlenbeck' n t f) :=
    hPt_c2.of_le (m := (1 : WithTop ℕ∞)) (by norm_num)
  have h_ofLp : ContDiff ℝ 1 (WithLp.ofLp (p := 2) (V := Fin n → ℝ)) :=
    PiLp.contDiff_ofLp
  have hcomp : ContDiff ℝ 1 (fun x : Gaussian.GaussianSpaceEuc n => ornsteinUhlenbeck' n t f x.ofLp) :=
    hPt_c1.comp h_ofLp
  change ContDiff ℝ 1
    (fun x : Gaussian.GaussianSpaceEuc n => ornsteinUhlenbeck' n t f x.ofLp + ε)
  exact hcomp.add contDiff_const

/-- The Leibniz statement for `A_ε`: for every smooth input `f`, every `ε > 0` and every
`t ∈ (0, T)`, `A_ε` has a derivative at `t` equal to
`q'(t) E[u^q log u] + q(t) ∫ u^(q-1) L u dγ`, where `u = P_t f + ε` and `L` is the
Ornstein–Uhlenbeck generator. It is definitionally the same proposition as
`MooGaussianAεSmoothRawDerivativeStep`. -/
def MooGaussianAεSmoothIntegralLeibnizStep (T : ℝ) : Prop :=
  ∀ {n : ℕ} (f : (Fin n → ℝ) → ℝ) (ε : ℝ),
    MooGaussianAεSmoothInput n f →
    0 < ε →
    ∀ t ∈ Set.Ioo (0 : ℝ) T,
      ∃ A',
        HasDerivAt (gaussianAε n f ε) A' t ∧
        A' =
          deriv gaussianGrossQ t *
            gaussianGrossMomentLog n (gaussianUε n f ε t) (gaussianGrossQ t) +
          gaussianGrossQ t *
            gaussianGrossRawDriftEuc n (gaussianUεEuc n f ε t) (gaussianGrossQ t)

theorem mooGaussianAεSmoothRawDerivativeStep_of_integralLeibniz
    (hderiv : MooGaussianAεSmoothIntegralLeibnizStep T) :
    MooGaussianAεSmoothRawDerivativeStep T := by
  exact hderiv

/-- The Gaussian log-Sobolev inequality on Euclidean space implies the smooth entropy bound
`Ent(u^q) ≤ (q²/2) ∫ u^(q-2) Γ(u) dγ` for `u = P_t f + ε`, by applying it to `u^(q/2)`. -/
theorem mooGaussianAεSmoothLogSobolevStep_of_euclideanLogSobolevSq
    (hls : GaussianEuclideanLogSobolevSq) :
    MooGaussianAεSmoothLogSobolevStep T := by
  intro n f ε hsmooth hε t ht
  let u : Gaussian.GaussianSpaceEuc n → ℝ := gaussianUεEuc n f ε t
  let q : ℝ := gaussianGrossQ t
  let v : Gaussian.GaussianSpaceEuc n → ℝ := fun x => u x ^ (q / 2)
  have hu_pos : ∀ x, 0 < u x :=
    gaussianUεEuc_pos (n := n) (f := f) (ε := ε) (t := t) (fun x => (hsmooth.range x).1) hε
  have hq_half : (1 : ℝ) ≤ q / 2 := by
    have hq : 2 ≤ q := gaussianGrossQ_two_le_of_mem_Ioo ht
    dsimp [q]
    linarith
  have hls_v :
      gaussianEntropyEuc n (fun x => v x ^ (2 : ℝ)) ≤
        2 * ∫ x, Gaussian.carreduChampSelfEuc v x ∂Gaussian.gaussianMeasureEuc n := by
    apply hls
    · intro x
      dsimp [v]
      exact Real.rpow_pos_of_pos (hu_pos x) _
    · dsimp [v, u, gaussianUεEuc]
      have hu_smooth : ContDiff ℝ 1 u :=
        gaussianUεEuc_contDiff_one_of_smoothInput hsmooth
      have hpow : ContDiff ℝ 1 (fun y : ℝ => y ^ (q / 2)) := by
        have hq_half' : ((1 : ℕ) : ℝ) ≤ q / 2 := by simpa using hq_half
        simpa using Real.contDiff_rpow_const_of_le (n := 1) hq_half'
      exact hpow.comp hu_smooth
  have hEnt_eq :
      gaussianGrossEntropy n (gaussianUε n f ε t) q =
        gaussianEntropyEuc n (fun x => v x ^ (2 : ℝ)) := by
    rw [show gaussianGrossEntropy n (gaussianUε n f ε t) q =
      gaussianGrossEntropy n (fun x => u (WithLp.toLp 2 x)) q by
      simp [u, gaussianUεEuc]]
    rw [gaussianGrossEntropy_eq_entropyEuc (u := u) (q := q)]
    congr 1
    funext x
    dsimp [v]
    have hpow :
        (u x ^ (q / 2)) ^ (2 : ℕ) = u x ^ q := by
      calc
        (u x ^ (q / 2)) ^ (2 : ℕ) = (u x ^ (q / 2)) ^ (2 : ℝ) := by
          simp
        _ = u x ^ ((q / 2) * 2) := by
          rw [← Real.rpow_mul (hu_pos x).le]
        _ = u x ^ q := by congr 1; ring
    simpa [pow_two] using hpow.symm
  have hGamma_eq :
      ∫ x, Gaussian.carreduChampSelfEuc v x ∂Gaussian.gaussianMeasureEuc n =
        ((q ^ 2) / 4) * gaussianGrossDirichletEuc n u q := by
    rw [gaussianGrossDirichletEuc]
    have hpoint :
        (fun x => Gaussian.carreduChampSelfEuc v x) =
          fun x => ((q / 2) ^ 2) * u x ^ (q - 2) * Gaussian.carreduChampSelfEuc u x := by
      funext x
      dsimp [v]
      exact carreduChampSelfEuc_rpow_comp
        (q := q) hq_half (gaussianUεEuc_contDiff_one_of_smoothInput hsmooth) hu_pos x
    simp_rw [hpoint]
    simp_rw [mul_assoc]
    have hconst :=
      MeasureTheory.integral_const_mul
        (μ := Gaussian.gaussianMeasureEuc n)
        ((q / 2) ^ 2)
        (fun x : Gaussian.GaussianSpaceEuc n => u x ^ (q - 2) * Gaussian.carreduChampSelfEuc u x)
    calc
      ∫ x, (q / 2) ^ 2 * (u x ^ (q - 2) * Gaussian.carreduChampSelfEuc u x) ∂Gaussian.gaussianMeasureEuc n
          = ((q / 2) ^ 2) *
              ∫ x, u x ^ (q - 2) * Gaussian.carreduChampSelfEuc u x ∂Gaussian.gaussianMeasureEuc n := by
                simpa [mul_assoc, mul_left_comm, mul_comm] using hconst
      _ = ((q ^ 2) / 4) *
            ∫ x, u x ^ (q - 2) * Gaussian.carreduChampSelfEuc u x ∂Gaussian.gaussianMeasureEuc n := by
              ring
  rw [hEnt_eq]
  calc
    gaussianEntropyEuc n (fun x => v x ^ (2 : ℝ))
        ≤ 2 * ∫ x, Gaussian.carreduChampSelfEuc v x ∂Gaussian.gaussianMeasureEuc n := hls_v
    _ = 2 * (((q ^ 2) / 4) * gaussianGrossDirichletEuc n u q) := by rw [hGamma_eq]
    _ = ((q ^ 2) / 2) * gaussianGrossDirichletEuc n u q := by ring

end

end Gaussian
