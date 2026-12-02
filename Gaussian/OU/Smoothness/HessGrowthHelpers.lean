import Gaussian.OU.Smoothness.Higher
import Gaussian.OU.KernelDensity.CurriedNorm

/-!
# Integral formulas for the first two derivatives of `P_t g`

The integrals `ouFirstDerivativeIntegral t g x = ∫ g(z) D_x K_t(x, z) dz` and
`ouSecondDerivativeIntegral`, with the kernel density `K_t(x, y) = ouKernelDensity t x y`, their
identification with the derivatives of `P_t g`, and the norm bounds that give
polynomial growth of the Hessian for bounded `g`.
-/

open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory ProbabilityTheory
open scoped Topology ENNReal

noncomputable section

namespace Regularization

open KernelInterior

/-- The first-derivative integral `x ↦ ∫ g(z) D_x K_t(x, z) dz` (Lebesgue measure), where
`K_t = ouKernelDensity t`; for bounded measurable `g` and `t > 0` it is the Fréchet derivative of
`P_t g`. -/
noncomputable def ouFirstDerivativeIntegral {n : ℕ} (t : ℝ)
    (g : (Fin n → ℝ) → ℝ) : (Fin n → ℝ) → ((Fin n → ℝ) →L[ℝ] ℝ) :=
  fun x => ∫ z, g z • fderiv ℝ (fun x' => ouKernelDensity t x' z) x

/-- The second-derivative integral `x ↦ ∫ g(z) D_x² K_t(x, z) dz` (Lebesgue measure), the
Fréchet derivative of `ouFirstDerivativeIntegral t g` for bounded measurable `g` and `t > 0`. -/
noncomputable def ouSecondDerivativeIntegral {n : ℕ} (t : ℝ)
    (g : (Fin n → ℝ) → ℝ) :
    (Fin n → ℝ) → ((Fin n → ℝ) →L[ℝ] ((Fin n → ℝ) →L[ℝ] ℝ)) :=
  fun x => ∫ z, g z • fderiv ℝ (fun x' =>
    fderiv ℝ (fun x'' => ouKernelDensity t x'' z) x') x

/-- For `t > 0` and bounded measurable `g`, the Fréchet derivative of `P_t g` is
`ouFirstDerivativeIntegral t g`. -/
lemma ornsteinUhlenbeck'_fderiv_eq_ouFirstDerivativeIntegral
    {n : ℕ} {t : ℝ} (ht : 0 < t)
    {g : (Fin n → ℝ) → ℝ} (hg_meas : Measurable g)
    {M : ℝ} (hM : ∀ y, |g y| ≤ M) :
    ∀ x, fderiv ℝ (ornsteinUhlenbeck' n t g) x = ouFirstDerivativeIntegral t g x := by
  intro x
  simpa [ouFirstDerivativeIntegral] using
    (ornsteinUhlenbeck'_hasFDerivAt_of_bdd (n := n) (t := t) ht hg_meas ⟨M, hM⟩ x).fderiv

lemma ouFirstDerivativeIntegral_hasFDerivAt
    {n : ℕ} {t : ℝ} (ht : 0 < t)
    {g : (Fin n → ℝ) → ℝ} (hg_meas : Measurable g)
    {M : ℝ} (hM : ∀ y, |g y| ≤ M) (y : Fin n → ℝ) :
    HasFDerivAt (𝕜 := ℝ) (ouFirstDerivativeIntegral t g)
      (ouSecondDerivativeIntegral t g y) y := by
  change HasFDerivAt (𝕜 := ℝ)
    (fun x => ∫ z, g z • fderiv ℝ (fun x' => ouKernelDensity t x' z) x)
    (ouSecondDerivativeIntegral t g y) y
  simpa [ouSecondDerivativeIntegral] using
    ornsteinUhlenbeck'_hasFDerivAt_fderivIntegral_of_bdd
      (n := n) (t := t) ht hg_meas ⟨M, hM⟩ y

/-- For `t > 0` and bounded measurable `g`, the Hessian entry `∂_j ∂_i P_t g(y)` equals
`ouSecondDerivativeIntegral t g y e_j e_i`. -/
lemma ornsteinUhlenbeck'_hess_component_eq
    {n : ℕ} {t : ℝ} (ht : 0 < t)
    {g : (Fin n → ℝ) → ℝ} (hg_meas : Measurable g)
    {M : ℝ} (hM : ∀ y, |g y| ≤ M)
    (i j : Fin n) (y : Fin n → ℝ) :
    let e_i : Fin n → ℝ := Pi.single (M := fun _ : Fin n => ℝ) i (1 : ℝ)
    let e_j : Fin n → ℝ := Pi.single (M := fun _ : Fin n => ℝ) j (1 : ℝ)
    gradient' (gradient' (ornsteinUhlenbeck' n t g) · i) y j =
      (ouSecondDerivativeIntegral t g y e_j) e_i := by
  intro e_i e_j
  have hfderiv_eq := ornsteinUhlenbeck'_fderiv_eq_ouFirstDerivativeIntegral
    (n := n) (t := t) ht hg_meas hM
  have hf'_has := ouFirstDerivativeIntegral_hasFDerivAt
    (n := n) (t := t) ht hg_meas hM y
  have hf''_eq : fderiv ℝ (ouFirstDerivativeIntegral t g) y =
      ouSecondDerivativeIntegral t g y := hf'_has.fderiv
  have hgrad_fun :
      (fun x => gradient' (ornsteinUhlenbeck' n t g) x i) =
        fun x => ouFirstDerivativeIntegral t g x e_i := by
    funext x
    have hdiffx : DifferentiableAt ℝ (ornsteinUhlenbeck' n t g) x :=
      (ornsteinUhlenbeck'_hasFDerivAt_of_bdd (n := n) (t := t) ht hg_meas ⟨M, hM⟩ x).differentiableAt
    have hgradx :=
      Gaussian.gradient_eq_fderiv (n := n) (f := ornsteinUhlenbeck' n t g) (y := x) i hdiffx
    simpa [hfderiv_eq x, e_i] using hgradx
  have hconst_has :
      HasFDerivAt (𝕜 := ℝ) (fun _ : Fin n → ℝ => e_i)
        (0 : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) y := by
    simpa using (hasFDerivAt_const (𝕜 := ℝ) e_i y)
  have hdiff_grad : DifferentiableAt ℝ (fun x => ouFirstDerivativeIntegral t g x e_i) y :=
    (hf'_has.clm_apply hconst_has).differentiableAt
  have hgrad_outer :
      gradient' (fun x => ouFirstDerivativeIntegral t g x e_i) y j =
        fderiv ℝ (fun x => ouFirstDerivativeIntegral t g x e_i) y e_j := by
    simpa [e_j] using
      (Gaussian.gradient_eq_fderiv (n := n) (f := fun x => ouFirstDerivativeIntegral t g x e_i)
        (y := y) j hdiff_grad)
  have hgrad_outer' :
      gradient' (fun x => gradient' (ornsteinUhlenbeck' n t g) x i) y j =
        fderiv ℝ (fun x => ouFirstDerivativeIntegral t g x e_i) y e_j := by
    simpa [hgrad_fun] using hgrad_outer
  have happly :
      (fderiv ℝ (fun x => ouFirstDerivativeIntegral t g x e_i) y) e_j =
        ((fderiv ℝ (ouFirstDerivativeIntegral t g) y) e_j) e_i := by
    rw [fderiv_clm_apply hf'_has.differentiableAt (differentiableAt_const e_i)]
    simp
  calc
    gradient' (fun x => gradient' (ornsteinUhlenbeck' n t g) x i) y j
        = fderiv ℝ (fun x => ouFirstDerivativeIntegral t g x e_i) y e_j := hgrad_outer'
    _ = ((fderiv ℝ (ouFirstDerivativeIntegral t g) y) e_j) e_i := by
        simpa using happly
    _ = (ouSecondDerivativeIntegral t g y e_j) e_i := by
        simp [hf''_eq]

lemma one_add_sq_sq_le_two_mul_one_add_fourth {u : ℝ} :
    (1 + u ^ (2 : ℕ)) ^ 2 ≤ 2 * (1 + u ^ (4 : ℕ)) := by
  have hsq : 0 ≤ (u ^ (2 : ℕ) - 1) ^ 2 := sq_nonneg (u ^ (2 : ℕ) - 1)
  nlinarith

lemma cbase_two_mul_poly4_le_one_add_two_cbase
    {Cbase u : ℝ} :
    Cbase * (2 * (1 + u ^ (4 : ℕ))) ≤ (1 + 2 * Cbase) * (1 + u ^ (4 : ℕ)) := by
  have hu : 0 ≤ 1 + u ^ (4 : ℕ) := by positivity
  nlinarith

lemma ouSecondDerivativeIntegral_moment_step
    {n : ℕ} {M C₁ A₂ K₂ I : ℝ} {y : Fin n → ℝ}
    (hfac_nonneg : 0 ≤ (M * (32 * C₁ ^ 2) * (1 + ‖y‖ ^ (2 : ℝ))))
    (hI : I ≤ A₂ * (1 + ‖y‖ ^ (2 : ℝ)) * K₂) :
    (M * (32 * C₁ ^ 2) * (1 + ‖y‖ ^ (2 : ℝ))) * I
      ≤ (M * (32 * C₁ ^ 2)) * (1 + ‖y‖ ^ (2 : ℝ)) * (A₂ * (1 + ‖y‖ ^ (2 : ℝ)) * K₂) := by
  apply mul_le_mul_of_nonneg_left hI
  exact hfac_nonneg

lemma cbase_mul_poly2_sq
    {n : ℕ} {M C₁ A₂ K₂ Cbase : ℝ} {y : Fin n → ℝ}
    (hCbase : Cbase = (M * (32 * C₁ ^ 2)) * (A₂ * K₂)) :
    (M * (32 * C₁ ^ 2)) * (1 + ‖y‖ ^ (2 : ℝ)) * (A₂ * (1 + ‖y‖ ^ (2 : ℝ)) * K₂)
      = Cbase * (1 + ‖y‖ ^ (2 : ℝ)) ^ 2 := by
  rw [hCbase]
  ring

lemma ouSecondDerivativeIntegral_tail_bound
    {n : ℕ} {t M C₁ A₂ K₂ Cbase : ℝ} {y : Fin n → ℝ}
    (hfac_nonneg : 0 ≤ M * (32 * C₁ ^ 2) * (1 + ‖y‖ ^ (2 : ℝ)))
    (h_moment :
      (∫ z : Fin n → ℝ, ouKernelDensity t y z * (1 + ‖z‖ ^ (2 : ℝ)) ∂volume) ≤
        A₂ * (1 + ‖y‖ ^ (2 : ℝ)) * K₂)
    (hCbase : Cbase = (M * (32 * C₁ ^ 2)) * (A₂ * K₂))
    (hCbase_nonneg : 0 ≤ Cbase) :
    (M * (32 * C₁ ^ 2) * (1 + ‖y‖ ^ (2 : ℝ))) *
        (∫ z : Fin n → ℝ, ouKernelDensity t y z * (1 + ‖z‖ ^ (2 : ℝ)) ∂volume)
      ≤ (1 + 2 * Cbase) * (1 + ‖y‖ ^ (4 : ℝ)) := by
  calc
    (M * (32 * C₁ ^ 2) * (1 + ‖y‖ ^ (2 : ℝ))) *
        (∫ z : Fin n → ℝ, ouKernelDensity t y z * (1 + ‖z‖ ^ (2 : ℝ)) ∂volume)
      ≤ (M * (32 * C₁ ^ 2)) * (1 + ‖y‖ ^ (2 : ℝ)) *
          (A₂ * (1 + ‖y‖ ^ (2 : ℝ)) * K₂) := by
          exact ouSecondDerivativeIntegral_moment_step (y := y) hfac_nonneg h_moment
    _ = Cbase * (1 + ‖y‖ ^ (2 : ℝ)) ^ 2 := by
          exact cbase_mul_poly2_sq (y := y) (Cbase := Cbase) hCbase
    _ ≤ Cbase * (2 * (1 + ‖y‖ ^ (4 : ℝ))) := by
          have hs'' : (1 + ‖y‖ ^ (2 : ℝ)) ^ 2 ≤ 2 * (1 + ‖y‖ ^ (4 : ℝ)) := by
            simpa [Real.rpow_natCast] using
              one_add_sq_sq_le_two_mul_one_add_fourth (u := ‖y‖)
          exact mul_le_mul_of_nonneg_left hs'' hCbase_nonneg
    _ ≤ (1 + 2 * Cbase) * (1 + ‖y‖ ^ (4 : ℝ)) := by
          simpa [Real.rpow_natCast] using
            cbase_two_mul_poly4_le_one_add_two_cbase (Cbase := Cbase) (u := ‖y‖)

lemma ouSecondDerivativeIntegral_pointwise_bound
    {n : ℕ} {t : ℝ} (ht : 0 < t)
    {g : (Fin n → ℝ) → ℝ} {M : ℝ}
    (hM : ∀ y, |g y| ≤ M) (hM_nonneg : 0 ≤ M)
    (y z : Fin n → ℝ) :
    let Fz :
      (Fin n → ℝ) → ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ) :=
        fun z => g z • fderiv ℝ (fun x' => fderiv ℝ (fun x'' => ouKernelDensity t x'' z) x') y
    ‖Fz z‖ ≤
      (M * (32 * (((n : ℝ) * (ouRho t + 1) / (ouSigma t)^2 + 1) ^ 2))) *
        ((1 + ‖y‖ ^ (2 : ℝ)) * ((1 + ‖z‖ ^ (2 : ℝ)) * ouKernelDensity t y z)) := by
  intro Fz
  have hK_nonneg : 0 ≤ ouKernelDensity t y z := ouKernelDensity_nonneg t y z
  have hD2 :
      ‖fderiv ℝ (fderiv ℝ (fun x' => ouKernelDensity t x' z)) y‖ ≤
        2 * (((n : ℝ) * (ouRho t + 1) / (ouSigma t)^2 + 1) ^ 2) *
          (1 + ‖y‖ + ‖z‖)^2 * ouKernelDensity t y z := by
    simpa using ouKernelDensity_fderiv_fderiv_norm_bound_poly (n := n) (t := t) ht y z
  have hpoly :
      (1 + ‖y‖ + ‖z‖)^2 ≤ (4 : ℝ)^2 * (1 + ‖y‖ ^ (2 : ℝ)) * (1 + ‖z‖ ^ (2 : ℝ)) := by
    have hy : 0 ≤ ‖y‖ := norm_nonneg y
    have hz : 0 ≤ ‖z‖ := norm_nonneg z
    simpa [Real.rpow_natCast] using
      (poly_bound_for_iteratedFDeriv (a := ‖y‖) (b := ‖z‖) hy hz 2)
  have hsmul :
      ‖Fz z‖ ≤
        |g z| * ‖fderiv ℝ (fun x' => fderiv ℝ (fun x'' => ouKernelDensity t x'' z) x') y‖ := by
    calc
      ‖Fz z‖
          ≤ ‖g z‖ *
              ‖fderiv ℝ (fun x' => fderiv ℝ (fun x'' => ouKernelDensity t x'' z) x') y‖ := by
                simpa [Fz] using
                  (ContinuousLinearMap.opNorm_smul_le (g z)
                    (fderiv ℝ (fun x' => fderiv ℝ (fun x'' => ouKernelDensity t x'' z) x') y))
      _ = |g z| *
            ‖fderiv ℝ (fun x' => fderiv ℝ (fun x'' => ouKernelDensity t x'' z) x') y‖ := by
            simp [Real.norm_eq_abs]
  calc
    ‖Fz z‖
        ≤ |g z| * ‖fderiv ℝ (fun x' => fderiv ℝ (fun x'' => ouKernelDensity t x'' z) x') y‖ := hsmul
    _ ≤ M * ‖fderiv ℝ (fun x' => fderiv ℝ (fun x'' => ouKernelDensity t x'' z) x') y‖ := by
          gcongr
          exact hM z
    _ ≤ M *
        (2 * (((n : ℝ) * (ouRho t + 1) / (ouSigma t)^2 + 1) ^ 2) *
          (1 + ‖y‖ + ‖z‖)^2 * ouKernelDensity t y z) := by
          gcongr
    _ ≤ M *
        (2 * (((n : ℝ) * (ouRho t + 1) / (ouSigma t)^2 + 1) ^ 2) *
          ((4 : ℝ)^2 * (1 + ‖y‖ ^ (2 : ℝ)) * (1 + ‖z‖ ^ (2 : ℝ))) *
          ouKernelDensity t y z) := by
          have h2C :
              0 ≤
                (2 : ℝ) * (((n : ℝ) * (ouRho t + 1) / (ouSigma t)^2 + 1) ^ 2) := by
            positivity
          have h' := mul_le_mul_of_nonneg_left hpoly h2C
          have h'' := mul_le_mul_of_nonneg_right h' hK_nonneg
          have h''' := mul_le_mul_of_nonneg_left h'' hM_nonneg
          simpa [mul_assoc, mul_left_comm, mul_comm] using h'''
    _ = (M * (32 * (((n : ℝ) * (ouRho t + 1) / (ouSigma t)^2 + 1) ^ 2))) *
          ((1 + ‖y‖ ^ (2 : ℝ)) * ((1 + ‖z‖ ^ (2 : ℝ)) *
          ouKernelDensity t y z)) := by
          ring

/-- For `t > 0` and `|g| ≤ M`, the operator norm of `ouSecondDerivativeIntegral t g y` is at most
`(1 + 2 Cbase)(1 + ‖y‖⁴)`, with the explicit constant `Cbase` depending on `n`, `t` and `M`. -/
lemma ouSecondDerivativeIntegral_norm_bound
    {n : ℕ} {t : ℝ} (ht : 0 < t)
    {g : (Fin n → ℝ) → ℝ} (hg_meas : Measurable g)
    {M : ℝ} (hM : ∀ y, |g y| ≤ M) (hM_nonneg : 0 ≤ M)
    (y : Fin n → ℝ) :
    let C₁ : ℝ := (n : ℝ) * (ouRho t + 1) / (ouSigma t)^2 + 1
    let γn : Measure (Fin n → ℝ) := Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
    let K₂ : ℝ := ∫ z : Fin n → ℝ, (1 + ‖z‖ ^ (2 : ℝ)) ∂γn
    let A₂ : ℝ := (1 + 2 ^ (2 : ℝ) * (|ouRho t| ^ (2 : ℝ) + |ouSigma t| ^ (2 : ℝ)))
    let Cbase : ℝ := (M * (32 * C₁ ^ 2)) * (A₂ * K₂)
    ‖ouSecondDerivativeIntegral t g y‖ ≤ (1 + 2 * Cbase) * (1 + ‖y‖ ^ (4 : ℝ)) := by
  intro C₁ γn K₂ A₂ Cbase
  have hCbase_nonneg : 0 ≤ Cbase := by
    dsimp [Cbase, A₂]
    positivity
  have hfac_nonneg : 0 ≤ M * (32 * C₁ ^ 2) * (1 + ‖y‖ ^ (2 : ℝ)) := by
    positivity
  let Fz : (Fin n → ℝ) → ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ) :=
    fun z => g z • fderiv ℝ (fun x' => fderiv ℝ (fun x'' => ouKernelDensity t x'' z) x') y
  have hint : Integrable Fz volume := by
    simpa [Fz, ouSecondDerivativeIntegral] using
      (integrable_bdd_smul_fderiv_fderiv_ouKernelDensity (n := n) (t := t) ht hg_meas hM hM_nonneg y)
  have hnorm_int :
      ‖ouSecondDerivativeIntegral t g y‖ ≤ ∫ z, ‖Fz z‖ := by
    simpa [ouSecondDerivativeIntegral, Fz] using
      (norm_integral_le_integral_norm
        (f := fun z => Fz z)
        (μ := volume))
  have hpoint :
      ∀ z, ‖Fz z‖ ≤
        (M * (32 * C₁ ^ 2)) * ((1 + ‖y‖ ^ (2 : ℝ)) * ((1 + ‖z‖ ^ (2 : ℝ)) * ouKernelDensity t y z)) := by
    intro z
    simpa [Fz] using
      ouSecondDerivativeIntegral_pointwise_bound
        (n := n) (t := t) ht (g := g) (M := M) hM hM_nonneg y z
  let RHS : (Fin n → ℝ) → ℝ :=
    fun z =>
      ouKernelDensity t y z *
        (M * (32 * C₁ ^ 2) * (1 + ‖y‖ ^ (2 : ℝ)) * (1 + ‖z‖ ^ (2 : ℝ)))
  have hrhs_int : Integrable RHS volume := by
    have hbase : Integrable (fun z : Fin n → ℝ => ouKernelDensity t y z * (1 + ‖z‖ ^ (2 : ℝ))) volume := by
      simpa [mul_assoc, mul_left_comm, mul_comm] using
        (integrable_poly_mul_ouKernelDensity (n := n) (t := t) ht (m := (2 : ℝ)) (by norm_num) y)
    have hconst := hbase.const_mul (M * (32 * C₁ ^ 2) * (1 + ‖y‖ ^ (2 : ℝ)))
    simpa [RHS, mul_assoc, mul_left_comm, mul_comm] using hconst
  have hint_norm : Integrable (fun z => ‖Fz z‖) volume := by
    have hmeasF : AEStronglyMeasurable Fz volume := by
      simpa [Fz] using hint.aestronglyMeasurable
    have hmeas :
        AEStronglyMeasurable (fun z => ‖Fz z‖) volume := by
      have hcont :
          Continuous
            (fun A :
              ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ) => ‖A‖) := by
        simpa [SeminormedAddGroup.toNorm, ContinuousLinearMap.hasOpNorm, ContinuousLinearMap.opNorm] using
          (continuous_norm :
            Continuous
              (fun A :
                ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ) =>
                  @Norm.norm _ SeminormedAddGroup.toNorm A))
      exact hcont.comp_aestronglyMeasurable hmeasF
    refine MeasureTheory.Integrable.mono' hrhs_int hmeas ?_
    refine ae_of_all _ ?_
    intro z
    have hz := hpoint z
    have hz' : ‖Fz z‖ ≤ RHS z := by
      simpa [RHS, mul_assoc, mul_left_comm, mul_comm] using hz
    have hnorm_norm : ‖‖Fz z‖‖ = ‖Fz z‖ := by
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    rw [hnorm_norm]
    exact hz'
  have h_int_le :
      (∫ z, ‖Fz z‖ ∂volume) ≤ (∫ z, RHS z ∂volume) := by
    refine MeasureTheory.integral_mono hint_norm hrhs_int ?_
    intro z
    have hz := hpoint z
    have hz' : ‖Fz z‖ ≤ RHS z := by
      simpa [RHS, mul_assoc, mul_left_comm, mul_comm] using hz
    exact hz'
  have h_moment :
      (∫ z : Fin n → ℝ, ouKernelDensity t y z * (1 + ‖z‖ ^ (2 : ℝ)) ∂volume) ≤
        A₂ * (1 + ‖y‖ ^ (2 : ℝ)) * K₂ := by
    have h :=
      integral_one_add_norm_rpow_mul_ouKernelDensity_le (n := n) (t := t) ht (m := (2 : ℝ)) (by norm_num) y
    simpa [γn, K₂, A₂, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] using h
  have hpull :
      (∫ z, RHS z ∂volume) =
        (M * (32 * C₁ ^ 2) * (1 + ‖y‖ ^ (2 : ℝ))) *
          (∫ z : Fin n → ℝ, ouKernelDensity t y z * (1 + ‖z‖ ^ (2 : ℝ)) ∂volume) := by
    have hRHS :
        RHS =
          fun z : Fin n → ℝ =>
            (M * (32 * C₁ ^ 2) * (1 + ‖y‖ ^ (2 : ℝ))) *
              (ouKernelDensity t y z * (1 + ‖z‖ ^ (2 : ℝ))) := by
      funext z
      dsimp [RHS]
      ring
    have h :=
      MeasureTheory.integral_const_mul (M * (32 * C₁ ^ 2) * (1 + ‖y‖ ^ (2 : ℝ)))
        (fun z : Fin n → ℝ => ouKernelDensity t y z * (1 + ‖z‖ ^ (2 : ℝ))) (μ := volume)
    rw [hRHS]
    exact h
  calc
    ‖ouSecondDerivativeIntegral t g y‖
        ≤ ∫ z, ‖Fz z‖ := hnorm_int
    _ ≤ ∫ z, RHS z ∂volume := h_int_le
    _ = (M * (32 * C₁ ^ 2) * (1 + ‖y‖ ^ (2 : ℝ))) *
          (∫ z : Fin n → ℝ, ouKernelDensity t y z * (1 + ‖z‖ ^ (2 : ℝ)) ∂volume) := hpull
    _ ≤ (1 + 2 * Cbase) * (1 + ‖y‖ ^ (4 : ℝ)) := by
          exact ouSecondDerivativeIntegral_tail_bound
            (y := y) hfac_nonneg h_moment rfl hCbase_nonneg

/-- Polynomial growth of the Hessian of `P_t g` for bounded measurable `g`: for `t > 0` and
`|g| ≤ M`, every entry satisfies `|∂_j ∂_i P_t g(y)| ≤ (1 + 2 Cbase)(1 + ‖y‖⁴)`. -/
lemma ornsteinUhlenbeck'_hess_component_bound_of_bdd
    {n : ℕ} {t : ℝ} (ht : 0 < t)
    {g : (Fin n → ℝ) → ℝ} (hg_meas : Measurable g)
    {M : ℝ} (hM : ∀ y, |g y| ≤ M) (hM_nonneg : 0 ≤ M)
    (i j : Fin n) (y : Fin n → ℝ) :
    let C₁ : ℝ := (n : ℝ) * (ouRho t + 1) / (ouSigma t)^2 + 1
    let γn : Measure (Fin n → ℝ) := Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
    let K₂ : ℝ := ∫ z : Fin n → ℝ, (1 + ‖z‖ ^ (2 : ℝ)) ∂γn
    let A₂ : ℝ := (1 + 2 ^ (2 : ℝ) * (|ouRho t| ^ (2 : ℝ) + |ouSigma t| ^ (2 : ℝ)))
    let Cbase : ℝ := (M * (32 * C₁ ^ 2)) * (A₂ * K₂)
    ‖gradient' (gradient' (ornsteinUhlenbeck' n t g) · i) y j‖ ≤
      (1 + 2 * Cbase) * (1 + ‖y‖ ^ (4 : ℝ)) := by
  intro C₁ γn K₂ A₂ Cbase
  let e_i : Fin n → ℝ := Pi.single (M := fun _ : Fin n => ℝ) i (1 : ℝ)
  let e_j : Fin n → ℝ := Pi.single (M := fun _ : Fin n => ℝ) j (1 : ℝ)
  have he_i : ‖e_i‖ = 1 := norm_pi_single_one i
  have he_j : ‖e_j‖ = 1 := norm_pi_single_one j
  have hgrad2_eq :
      gradient' (gradient' (ornsteinUhlenbeck' n t g) · i) y j =
        (ouSecondDerivativeIntegral t g y e_j) e_i := by
    simpa [e_i, e_j] using
      ornsteinUhlenbeck'_hess_component_eq
        (n := n) (t := t) ht hg_meas hM i j y
  have hcomponent :
      ‖(ouSecondDerivativeIntegral t g y e_j) e_i‖ ≤ ‖ouSecondDerivativeIntegral t g y‖ := by
    simpa using norm_clm2_apply_apply_le_of_unit
      (T := ouSecondDerivativeIntegral t g y) he_j he_i
  have hintegral :
      ‖ouSecondDerivativeIntegral t g y‖ ≤ (1 + 2 * Cbase) * (1 + ‖y‖ ^ (4 : ℝ)) := by
    simpa [C₁, γn, K₂, A₂, Cbase] using
      ouSecondDerivativeIntegral_norm_bound
        (n := n) (t := t) ht hg_meas hM hM_nonneg y
  calc
    ‖gradient' (gradient' (ornsteinUhlenbeck' n t g) · i) y j‖
        = ‖(ouSecondDerivativeIntegral t g y e_j) e_i‖ := by
          simp [hgrad2_eq]
    _ ≤ ‖ouSecondDerivativeIntegral t g y‖ := hcomponent
    _ ≤ (1 + 2 * Cbase) * (1 + ‖y‖ ^ (4 : ℝ)) := hintegral

end Regularization

end
end Gaussian
