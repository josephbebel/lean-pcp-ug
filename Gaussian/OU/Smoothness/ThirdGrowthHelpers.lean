import Gaussian.OU.Smoothness.HessGrowthHelpers

/-!
# Integral formula for the third derivative of `P_t g`

The integral `ouThirdDerivativeIntegral t g x = ∫ g(z) D_x³ K_t(x, z) dz`, with the
kernel density `K_t(x, y) = ouKernelDensity t x y`, its identification with the third derivative
of `P_t g`, and the norm bounds used for polynomial growth.
-/

open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory ProbabilityTheory
open scoped Topology ENNReal

noncomputable section

namespace Regularization

open KernelInterior

/-- The third-derivative integral `x ↦ ∫ g(z) D_x³ K_t(x, z) dz` (Lebesgue measure), where
`K_t = ouKernelDensity t`; for bounded measurable `g` and `t > 0` it is the Fréchet derivative of
`ouSecondDerivativeIntegral t g`. -/
noncomputable def ouThirdDerivativeIntegral {n : ℕ} (t : ℝ)
    (g : (Fin n → ℝ) → ℝ) :
    (Fin n → ℝ) → ((Fin n → ℝ) →L[ℝ] ((Fin n → ℝ) →L[ℝ] ((Fin n → ℝ) →L[ℝ] ℝ))) :=
  fun x => ∫ z, g z • fderiv ℝ (fun x' =>
    fderiv ℝ (fun x'' => fderiv ℝ (fun x''' => ouKernelDensity t x''' z) x'') x') x

lemma ouSecondDerivativeIntegral_hasFDerivAt
    {n : ℕ} {t : ℝ} (ht : 0 < t)
    {g : (Fin n → ℝ) → ℝ} (hg_meas : Measurable g)
    {M : ℝ} (hM : ∀ y, |g y| ≤ M) (y : Fin n → ℝ) :
    HasFDerivAt (𝕜 := ℝ) (ouSecondDerivativeIntegral t g)
      (ouThirdDerivativeIntegral t g y) y := by
  change HasFDerivAt (𝕜 := ℝ)
    (fun x => ∫ z, g z • fderiv ℝ (fun x' =>
      fderiv ℝ (fun x'' => ouKernelDensity t x'' z) x') x)
    (ouThirdDerivativeIntegral t g y) y
  simpa [ouThirdDerivativeIntegral] using
    ornsteinUhlenbeck'_hasFDerivAt_fderiv_fderivIntegral_of_bdd
      (n := n) (t := t) ht hg_meas ⟨M, hM⟩ y

/-- For `t > 0` and bounded measurable `g`, the third partial derivative `∂_k ∂_j ∂_i P_t g(y)`
equals `ouThirdDerivativeIntegral t g y e_k e_j e_i`. -/
lemma ornsteinUhlenbeck'_third_component_eq
    {n : ℕ} {t : ℝ} (ht : 0 < t)
    {g : (Fin n → ℝ) → ℝ} (hg_meas : Measurable g)
    {M : ℝ} (hM : ∀ y, |g y| ≤ M)
    (i j k : Fin n) (y : Fin n → ℝ) :
    let e_i : Fin n → ℝ := Pi.single (M := fun _ : Fin n => ℝ) i (1 : ℝ)
    let e_j : Fin n → ℝ := Pi.single (M := fun _ : Fin n => ℝ) j (1 : ℝ)
    let e_k : Fin n → ℝ := Pi.single (M := fun _ : Fin n => ℝ) k (1 : ℝ)
    gradient' (gradient' (gradient' (ornsteinUhlenbeck' n t g) · i) · j) y k =
      ((ouThirdDerivativeIntegral t g y e_k) e_j) e_i := by
  intro e_i e_j e_k
  have hfderiv_eq := ornsteinUhlenbeck'_fderiv_eq_ouFirstDerivativeIntegral
    (n := n) (t := t) ht hg_meas hM
  have hf'_has := ouFirstDerivativeIntegral_hasFDerivAt
    (n := n) (t := t) ht hg_meas hM y
  have hf''_has := ouSecondDerivativeIntegral_hasFDerivAt
    (n := n) (t := t) ht hg_meas hM y
  have hf''_eq : fderiv ℝ (ouFirstDerivativeIntegral t g) y =
      ouSecondDerivativeIntegral t g y := hf'_has.fderiv
  have hf'''_eq : fderiv ℝ (ouSecondDerivativeIntegral t g) y =
      ouThirdDerivativeIntegral t g y := hf''_has.fderiv
  have hgrad_fun :
      (fun x => gradient' (ornsteinUhlenbeck' n t g) x i) =
        fun x => ouFirstDerivativeIntegral t g x e_i := by
    funext x
    have hdiffx : DifferentiableAt ℝ (ornsteinUhlenbeck' n t g) x :=
      (ornsteinUhlenbeck'_hasFDerivAt_of_bdd (n := n) (t := t) ht hg_meas ⟨M, hM⟩ x).differentiableAt
    have hgradx :=
      Gaussian.gradient_eq_fderiv (n := n) (f := ornsteinUhlenbeck' n t g) (y := x) i hdiffx
    simpa [hfderiv_eq x, e_i] using hgradx
  have hgrad2_fun :
      (fun x => gradient' (gradient' (ornsteinUhlenbeck' n t g) · i) x j) =
        fun x => (ouSecondDerivativeIntegral t g x e_j) e_i := by
    funext x
    have hf'_has_x : HasFDerivAt (𝕜 := ℝ) (ouFirstDerivativeIntegral t g)
        (ouSecondDerivativeIntegral t g x) x := by
      exact ouFirstDerivativeIntegral_hasFDerivAt (n := n) (t := t) ht hg_meas hM x
    have hf''_eq_x : fderiv ℝ (ouFirstDerivativeIntegral t g) x =
        ouSecondDerivativeIntegral t g x := hf'_has_x.fderiv
    have hdiff1 : DifferentiableAt ℝ (fun x => ouFirstDerivativeIntegral t g x e_i) x :=
      (hf'_has_x.clm_apply (hasFDerivAt_const (𝕜 := ℝ) e_i x)).differentiableAt
    have hdiff_grad : DifferentiableAt ℝ (fun x => gradient' (ornsteinUhlenbeck' n t g) x i) x := by
      simpa [hgrad_fun] using hdiff1
    have houter :
        gradient' (fun x => gradient' (ornsteinUhlenbeck' n t g) x i) x j =
          (fderiv ℝ (fun x => ouFirstDerivativeIntegral t g x e_i) x) e_j := by
      simpa [hgrad_fun, e_j] using
        (Gaussian.gradient_eq_fderiv (n := n)
          (f := fun x => gradient' (ornsteinUhlenbeck' n t g) x i) (y := x) j hdiff_grad)
    have happly :
        (fderiv ℝ (fun x => ouFirstDerivativeIntegral t g x e_i) x) e_j =
          ((fderiv ℝ (ouFirstDerivativeIntegral t g) x) e_j) e_i := by
      have hc : DifferentiableAt ℝ (ouFirstDerivativeIntegral t g) x := hf'_has_x.differentiableAt
      have hu : DifferentiableAt ℝ (fun _ : Fin n → ℝ => e_i) x := differentiableAt_const e_i
      rw [fderiv_clm_apply (𝕜 := ℝ) (c := ouFirstDerivativeIntegral t g)
        (u := fun _ : Fin n → ℝ => e_i) (x := x) hc hu]
      simp
    calc
      gradient' (gradient' (ornsteinUhlenbeck' n t g) · i) x j
          = gradient' (fun x => gradient' (ornsteinUhlenbeck' n t g) x i) x j := rfl
      _ = (fderiv ℝ (fun x => ouFirstDerivativeIntegral t g x e_i) x) e_j := houter
      _ = ((fderiv ℝ (ouFirstDerivativeIntegral t g) x) e_j) e_i := happly
      _ = (ouSecondDerivativeIntegral t g x e_j) e_i := by simp [hf''_eq_x]
  have hdiff2 : DifferentiableAt ℝ (fun x => (ouSecondDerivativeIntegral t g x e_j) e_i) y :=
    ((hf''_has.clm_apply (hasFDerivAt_const (𝕜 := ℝ) e_j y)).clm_apply
      (hasFDerivAt_const (𝕜 := ℝ) e_i y)).differentiableAt
  have hdiff2' :
      DifferentiableAt ℝ (fun x => gradient' (gradient' (ornsteinUhlenbeck' n t g) · i) x j) y := by
    simpa [hgrad2_fun] using hdiff2
  have houter3 :
      gradient' (fun x => gradient' (gradient' (ornsteinUhlenbeck' n t g) · i) x j) y k =
        (fderiv ℝ (fun x => gradient' (gradient' (ornsteinUhlenbeck' n t g) · i) x j) y) e_k := by
    simpa [e_k] using
      (Gaussian.gradient_eq_fderiv (n := n)
        (f := fun x => gradient' (gradient' (ornsteinUhlenbeck' n t g) · i) x j) (y := y) k hdiff2')
  have houter3' :
      gradient' (gradient' (gradient' (ornsteinUhlenbeck' n t g) · i) · j) y k =
        (fderiv ℝ (fun x => (ouSecondDerivativeIntegral t g x e_j) e_i) y) e_k := by
    simpa [hgrad2_fun] using houter3
  have happly3 :
      (fderiv ℝ (fun x => (ouSecondDerivativeIntegral t g x e_j) e_i) y) e_k =
        ((fderiv ℝ (ouSecondDerivativeIntegral t g) y e_k) e_j) e_i := by
    have hdiff_f''_ej : DifferentiableAt ℝ (fun x => ouSecondDerivativeIntegral t g x e_j) y :=
      (hf''_has.clm_apply (hasFDerivAt_const (𝕜 := ℝ) e_j y)).differentiableAt
    have hu_i : DifferentiableAt ℝ (fun _ : Fin n → ℝ => e_i) y := differentiableAt_const e_i
    have hu_j : DifferentiableAt ℝ (fun _ : Fin n → ℝ => e_j) y := differentiableAt_const e_j
    have hc_f'' : DifferentiableAt ℝ (ouSecondDerivativeIntegral t g) y := hf''_has.differentiableAt
    have h1 :
        (fderiv ℝ (fun x => ouSecondDerivativeIntegral t g x e_j) y) e_k =
          ((fderiv ℝ (ouSecondDerivativeIntegral t g) y) e_k) e_j := by
      rw [fderiv_clm_apply (𝕜 := ℝ) (c := ouSecondDerivativeIntegral t g)
        (u := fun _ : Fin n → ℝ => e_j) (x := y) hc_f'' hu_j]
      simp
    rw [fderiv_clm_apply (𝕜 := ℝ) (c := fun x => ouSecondDerivativeIntegral t g x e_j)
      (u := fun _ : Fin n → ℝ => e_i) (x := y) hdiff_f''_ej hu_i]
    simp [h1]
  calc
    gradient' (gradient' (gradient' (ornsteinUhlenbeck' n t g) · i) · j) y k
        = (fderiv ℝ (fun x => (ouSecondDerivativeIntegral t g x e_j) e_i) y) e_k := houter3'
    _ = ((fderiv ℝ (ouSecondDerivativeIntegral t g) y e_k) e_j) e_i := happly3
    _ = ((ouThirdDerivativeIntegral t g y e_k) e_j) e_i := by simp [hf'''_eq]

lemma ouThirdDerivativeIntegral_pointwise_bound
    {n : ℕ} {t M C₁ : ℝ} (ht : 0 < t)
    {g : (Fin n → ℝ) → ℝ}
    (hM : ∀ y, |g y| ≤ M) (hM_nonneg : 0 ≤ M) (hC₁_nonneg : 0 ≤ C₁)
    (hC₁ : C₁ = (n : ℝ) * (ouRho t + 1) / (ouSigma t)^2 + 1)
    (y z : Fin n → ℝ) :
    let Fz :
      (Fin n → ℝ) →
        (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ :=
      fun z =>
        g z •
          fderiv ℝ (fun x' =>
            fderiv ℝ (fun x'' => fderiv ℝ (fun x''' => ouKernelDensity t x''' z) x'') x') y
    ‖Fz z‖ ≤
      ouKernelDensity t y z *
        (M * (256 * C₁ ^ 3) * (1 + ‖y‖ ^ (3 : ℝ)) * (1 + ‖z‖ ^ (3 : ℝ))) := by
  intro Fz
  have hD3 :
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fun x' => ouKernelDensity t x' z))) y‖ ≤
        4 * C₁ ^ 3 * (1 + ‖y‖ + ‖z‖) ^ 3 * ouKernelDensity t y z := by
    simpa [hC₁] using
      (ouKernelDensity_fderiv_fderiv_fderiv_norm_bound (n := n) (t := t) ht y z)
  have hpoly :
      (1 + ‖y‖ + ‖z‖) ^ 3 ≤ (4 : ℝ) ^ 3 * (1 + ‖y‖ ^ (3 : ℝ)) * (1 + ‖z‖ ^ (3 : ℝ)) := by
    have hy : 0 ≤ ‖y‖ := norm_nonneg y
    have hz : 0 ≤ ‖z‖ := norm_nonneg z
    simpa [Real.rpow_natCast] using
      (poly_bound_for_iteratedFDeriv (a := ‖y‖) (b := ‖z‖) hy hz 3)
  have hgz : |g z| ≤ M := hM z
  have hK : 0 ≤ ouKernelDensity t y z := ouKernelDensity_nonneg t y z
  calc
    ‖Fz z‖
        = ‖g z‖ * ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fun x' => ouKernelDensity t x' z))) y‖ := by
          simp [Fz, norm_smul]
    _ = |g z| * ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fun x' => ouKernelDensity t x' z))) y‖ := by
          simp [Real.norm_eq_abs]
    _ ≤ M * ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fun x' => ouKernelDensity t x' z))) y‖ := by
          gcongr
    _ ≤ M * (4 * C₁ ^ 3 * (1 + ‖y‖ + ‖z‖) ^ 3 * ouKernelDensity t y z) := by
          gcongr
    _ ≤ M *
        (4 * C₁ ^ 3 * ((4 : ℝ) ^ 3 * (1 + ‖y‖ ^ (3 : ℝ)) * (1 + ‖z‖ ^ (3 : ℝ))) *
          ouKernelDensity t y z) := by
          have hC : 0 ≤ 4 * C₁ ^ 3 := by positivity
          have hmul :
              4 * C₁ ^ 3 * (1 + ‖y‖ + ‖z‖) ^ 3 * ouKernelDensity t y z ≤
                4 * C₁ ^ 3 * ((4 : ℝ) ^ 3 * (1 + ‖y‖ ^ (3 : ℝ)) * (1 + ‖z‖ ^ (3 : ℝ))) *
                  ouKernelDensity t y z := by
            have h' :
                4 * C₁ ^ 3 * (1 + ‖y‖ + ‖z‖) ^ 3 ≤
                  4 * C₁ ^ 3 * ((4 : ℝ) ^ 3 * (1 + ‖y‖ ^ (3 : ℝ)) * (1 + ‖z‖ ^ (3 : ℝ))) := by
              exact mul_le_mul_of_nonneg_left hpoly hC
            have h'' := mul_le_mul_of_nonneg_right h' hK
            simpa [mul_assoc] using h''
          exact mul_le_mul_of_nonneg_left hmul hM_nonneg
    _ = ouKernelDensity t y z *
          (M * (256 * C₁ ^ 3) * (1 + ‖y‖ ^ (3 : ℝ)) * (1 + ‖z‖ ^ (3 : ℝ))) := by
          ring

lemma ouThirdDerivativeIntegral_tail_bound
    {n : ℕ} {t M C₁ K₃ A₃ Cbase : ℝ} {y : Fin n → ℝ}
    (hfac_nonneg : 0 ≤ M * (256 * C₁ ^ 3) * (1 + ‖y‖ ^ (3 : ℝ)))
    (h_moment :
      (∫ z : Fin n → ℝ, ouKernelDensity t y z * (1 + ‖z‖ ^ (3 : ℝ)) ∂volume) ≤
        A₃ * (1 + ‖y‖ ^ (3 : ℝ)) * K₃)
    (hCbase : Cbase = (M * (256 * C₁ ^ 3)) * (A₃ * K₃))
    (hCbase_nonneg : 0 ≤ Cbase) :
    (M * (256 * C₁ ^ 3) * (1 + ‖y‖ ^ (3 : ℝ))) *
        (∫ z : Fin n → ℝ, ouKernelDensity t y z * (1 + ‖z‖ ^ (3 : ℝ)) ∂volume)
      ≤ (1 + 2 * Cbase) * (1 + ‖y‖ ^ (6 : ℝ)) := by
  have hsq_le :
      (1 + ‖y‖ ^ (3 : ℝ)) ^ 2 ≤ 2 * (1 + ‖y‖ ^ (6 : ℝ)) := by
    have hnat :
        (1 + ‖y‖ ^ (3 : ℕ)) ^ 2 ≤ 2 * (1 + ‖y‖ ^ (6 : ℕ)) := by
      set a : ℝ := ‖y‖ ^ (3 : ℕ)
      have htwo : 2 * a ≤ 1 + a ^ 2 := by
        have hsq : 0 ≤ (a - 1) ^ 2 := sq_nonneg (a - 1)
        nlinarith
      have h : (1 + a) ^ 2 ≤ 2 * (1 + a ^ 2) := by
        calc
          (1 + a) ^ 2 = 1 + 2 * a + a ^ 2 := by ring
          _ ≤ 1 + (1 + a ^ 2) + a ^ 2 := by gcongr
          _ = 2 * (1 + a ^ 2) := by ring
      have ha2 : a ^ 2 = ‖y‖ ^ (6 : ℕ) := by
        dsimp [a]
        simpa [pow_mul] using (pow_mul ‖y‖ 3 2).symm
      simpa [a, ha2] using h
    simpa [Real.rpow_natCast] using hnat
  calc
    (M * (256 * C₁ ^ 3) * (1 + ‖y‖ ^ (3 : ℝ))) *
        (∫ z : Fin n → ℝ, ouKernelDensity t y z * (1 + ‖z‖ ^ (3 : ℝ)) ∂volume)
      ≤ (M * (256 * C₁ ^ 3)) * (1 + ‖y‖ ^ (3 : ℝ)) * (A₃ * (1 + ‖y‖ ^ (3 : ℝ)) * K₃) := by
          exact mul_le_mul_of_nonneg_left h_moment hfac_nonneg
    _ = Cbase * (1 + ‖y‖ ^ (3 : ℝ)) ^ 2 := by
          simp [hCbase, pow_two, mul_assoc, mul_left_comm, mul_comm]
    _ ≤ Cbase * (2 * (1 + ‖y‖ ^ (6 : ℝ))) := by
          gcongr
    _ ≤ (1 + 2 * Cbase) * (1 + ‖y‖ ^ (6 : ℝ)) := by
          have hnonneg : 0 ≤ 1 + ‖y‖ ^ (6 : ℝ) := by positivity
          have hC : 2 * Cbase ≤ 1 + 2 * Cbase := by linarith
          have h' := mul_le_mul_of_nonneg_right hC hnonneg
          calc
            Cbase * (2 * (1 + ‖y‖ ^ (6 : ℝ))) = (2 * Cbase) * (1 + ‖y‖ ^ (6 : ℝ)) := by ring
            _ ≤ (1 + 2 * Cbase) * (1 + ‖y‖ ^ (6 : ℝ)) := h'

/-- For `t > 0` and `|g| ≤ M`, the operator norm of `ouThirdDerivativeIntegral t g y` is at most
`(1 + 2 Cbase)(1 + ‖y‖⁶)`, where `Cbase = M · 256 C₁³ · A₃ K₃` and the constants `C₁`, `A₃`, `K₃`
are fixed by the equations `hC₁`, `hA₃`, `hK₃`. -/
lemma ouThirdDerivativeIntegral_norm_bound
    {n : ℕ} {t M C₁ K₃ A₃ Cbase : ℝ} (ht : 0 < t)
    {g : (Fin n → ℝ) → ℝ} (hg_meas : Measurable g)
    (hM : ∀ y, |g y| ≤ M) (hM_nonneg : 0 ≤ M) (hC₁_nonneg : 0 ≤ C₁)
    (hC₁ : C₁ = (n : ℝ) * (ouRho t + 1) / (ouSigma t)^2 + 1)
    (hCbase_nonneg : 0 ≤ Cbase)
    (hK₃ : K₃ = ∫ z : Fin n → ℝ, (1 + ‖z‖ ^ (3 : ℝ)) ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1))
    (hA₃ : A₃ = 1 + 2 ^ (3 : ℝ) * (|ouRho t| ^ (3 : ℝ) + |ouSigma t| ^ (3 : ℝ)))
    (hCbase : Cbase = (M * (256 * C₁ ^ 3)) * (A₃ * K₃))
    (y : Fin n → ℝ) :
    ‖ouThirdDerivativeIntegral t g y‖ ≤ (1 + 2 * Cbase) * (1 + ‖y‖ ^ (6 : ℝ)) := by
  let Fz :
      (Fin n → ℝ) →
        (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ :=
    fun z =>
      g z •
        fderiv ℝ (fun x' =>
          fderiv ℝ (fun x'' => fderiv ℝ (fun x''' => ouKernelDensity t x''' z) x'') x') y
  let RHS : (Fin n → ℝ) → ℝ :=
    fun z =>
      ouKernelDensity t y z *
        (M * (256 * C₁ ^ 3) * (1 + ‖y‖ ^ (3 : ℝ)) * (1 + ‖z‖ ^ (3 : ℝ)))
  have hfac_nonneg : 0 ≤ M * (256 * C₁ ^ 3) * (1 + ‖y‖ ^ (3 : ℝ)) := by
    positivity
  have hmeasF : AEStronglyMeasurable Fz volume := by
    have hmeasK :
        Measurable (fun z : Fin n → ℝ =>
          fderiv ℝ (fun x' =>
            fderiv ℝ (fun x'' => fderiv ℝ (fun x''' => ouKernelDensity t x''' z) x'') x') y) := by
      simpa using measurable_fderiv_fderiv_fderiv_ouKernelDensity (n := n) (t := t) ht y
    let : SMul ℝ
        ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ) :=
      ContinuousLinearMap.instSMul
    exact hg_meas.aestronglyMeasurable.smul hmeasK.aestronglyMeasurable
  have hpoint : ∀ z, ‖Fz z‖ ≤ RHS z := by
    intro z
    simpa [RHS, Fz] using
      ouThirdDerivativeIntegral_pointwise_bound
        (n := n) (t := t) (M := M) (C₁ := C₁) ht hM hM_nonneg hC₁_nonneg hC₁ y z
  have hrhs_int : Integrable RHS volume := by
    have hbase : Integrable (fun z : Fin n → ℝ => (1 + ‖z‖ ^ (3 : ℝ)) * ouKernelDensity t y z) volume := by
      simpa using
        integrable_poly_mul_ouKernelDensity (n := n) (t := t) ht (m := (3 : ℝ)) (by norm_num) y
    have hconst := hbase.const_mul (M * (256 * C₁ ^ 3) * (1 + ‖y‖ ^ (3 : ℝ)))
    simpa [RHS, mul_assoc, mul_left_comm, mul_comm] using hconst
  have hint_norm : Integrable (fun z => ‖Fz z‖) volume := by
    have hmeas_norm : AEStronglyMeasurable (fun z => ‖Fz z‖) volume := hmeasF.norm
    refine MeasureTheory.Integrable.mono' hrhs_int hmeas_norm ?_
    exact ae_of_all _ fun z => by
      have hz := hpoint z
      simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg (Fz z))] using hz
  have h_int_le : (∫ z, ‖Fz z‖ ∂volume) ≤ (∫ z, RHS z ∂volume) := by
    refine MeasureTheory.integral_mono hint_norm hrhs_int ?_
    intro z
    exact hpoint z
  have h_moment :
      (∫ z : Fin n → ℝ, ouKernelDensity t y z * (1 + ‖z‖ ^ (3 : ℝ)) ∂volume) ≤
        A₃ * (1 + ‖y‖ ^ (3 : ℝ)) * K₃ := by
    have h :=
      integral_one_add_norm_rpow_mul_ouKernelDensity_le (n := n) (t := t) ht (m := (3 : ℝ)) (by norm_num) y
    simpa [hK₃, hA₃, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] using h
  have hpull :
      (∫ z, RHS z ∂volume) =
        (M * (256 * C₁ ^ 3) * (1 + ‖y‖ ^ (3 : ℝ))) *
          (∫ z : Fin n → ℝ, ouKernelDensity t y z * (1 + ‖z‖ ^ (3 : ℝ)) ∂volume) := by
    have h :=
      MeasureTheory.integral_const_mul (M * (256 * C₁ ^ 3) * (1 + ‖y‖ ^ (3 : ℝ)))
        (fun z : Fin n → ℝ => ouKernelDensity t y z * (1 + ‖z‖ ^ (3 : ℝ))) (μ := volume)
    simpa [RHS, mul_assoc, mul_left_comm, mul_comm] using h
  have hnorm_int : ‖ouThirdDerivativeIntegral t g y‖ ≤ ∫ z, ‖Fz z‖ := by
    simpa [ouThirdDerivativeIntegral, Fz] using
      (norm_integral_le_integral_norm (f := fun z => Fz z) (μ := volume))
  calc
    ‖ouThirdDerivativeIntegral t g y‖
        ≤ ∫ z, ‖Fz z‖ := hnorm_int
    _ ≤ ∫ z, RHS z ∂volume := h_int_le
    _ = (M * (256 * C₁ ^ 3) * (1 + ‖y‖ ^ (3 : ℝ))) *
          (∫ z : Fin n → ℝ, ouKernelDensity t y z * (1 + ‖z‖ ^ (3 : ℝ)) ∂volume) := hpull
    _ ≤ (1 + 2 * Cbase) * (1 + ‖y‖ ^ (6 : ℝ)) := by
          exact ouThirdDerivativeIntegral_tail_bound
            (n := n) (t := t) (y := y) hfac_nonneg h_moment hCbase hCbase_nonneg

end Regularization

end
end Gaussian
