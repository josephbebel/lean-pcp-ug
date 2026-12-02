import Gaussian.Bivariate.Defs
import Mathlib.Probability.Distributions.Gaussian.CharFun

/-!
# Sum-difference decomposition of correlated Gaussians

For `(X, Y) ~ bivariateGaussian ρ` with `0 < ρ < 1`, the variables `Z₁ = (X + Y)/2` and
`Z₂ = (X - Y)/2` are independent centered Gaussians of variances `(1 + ρ)/2` and `(1 - ρ)/2`
(`bivariateGaussian_map_z1z2`). The file also shows that the standard Gaussian product measure
is invariant under `x ↦ -x`, so that an odd function `g` satisfies `μ{g ≥ t} = μ{g ≤ -t}` and
has median zero (`gaussian_pi_median_zero`). The main example is the shift difference
`z₂ ↦ v(z₁ + z₂) - v(z₁ - z₂)`, which is odd and `2L`-Lipschitz when `v` is `L`-Lipschitz.
-/

open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory

variable {n r : ℕ}

open Classical

/-! ### Z₁/Z₂ decomposition of correlated Gaussians -/

/-- For independent standard Gaussians `Z₁, Z₂`, `aZ₁ + bZ₂ ~ N(0, a² + b²)`. -/
lemma gaussianLinearCombination_map {a b : ℝ} :
    MeasureTheory.Measure.map (fun z : ℝ × ℝ => a * z.1 + b * z.2)
        ((ProbabilityTheory.gaussianReal 0 1).prod (ProbabilityTheory.gaussianReal 0 1)) =
      ProbabilityTheory.gaussianReal 0 ⟨a^2 + b^2, by positivity⟩ := by
  let μ' := ProbabilityTheory.gaussianReal 0 1
  let P' := μ'.prod μ'
  let X : ℝ × ℝ → ℝ := fun z => a * z.1
  let Y : ℝ × ℝ → ℝ := fun z => b * z.2
  have hXY : ProbabilityTheory.IndepFun X Y P' := by
    have h_fst : AEMeasurable (fun x : ℝ => x) μ' := aemeasurable_id
    have h_snd : AEMeasurable (fun x : ℝ => x) μ' := aemeasurable_id
    have h_indep := ProbabilityTheory.indepFun_prod₀ h_fst h_snd
    exact h_indep.comp (measurable_const_mul a) (measurable_const_mul b)
  have hX : P'.map X = ProbabilityTheory.gaussianReal 0 ⟨a^2, sq_nonneg a⟩ := by
    have h_prob : μ' Set.univ = 1 := MeasureTheory.measure_univ
    calc P'.map X
      _ = (μ'.prod μ').map ((fun x => a * x) ∘ Prod.fst) := rfl
      _ = (Measure.map Prod.fst (μ'.prod μ')).map (fun x => a * x) := by
          rw [MeasureTheory.Measure.map_map (measurable_const_mul a) measurable_fst]
      _ = (μ' Set.univ • μ').map (fun x => a * x) := by rw [MeasureTheory.Measure.map_fst_prod]
      _ = μ'.map (fun x => a * x) := by rw [h_prob, one_smul]
      _ = ProbabilityTheory.gaussianReal 0 (NNReal.mk (a ^ 2) (sq_nonneg a)) := by
          rw [ProbabilityTheory.gaussianReal_map_const_mul]
          simp only [mul_zero, mul_one]
      _ = ProbabilityTheory.gaussianReal 0 ⟨a^2, sq_nonneg a⟩ := by
          rw [show (NNReal.mk (a ^ 2) (sq_nonneg a)) = (⟨a ^ 2, sq_nonneg a⟩ : NNReal) by rfl]
  have hY : P'.map Y = ProbabilityTheory.gaussianReal 0 ⟨b^2, sq_nonneg b⟩ := by
    have h_prob : μ' Set.univ = 1 := MeasureTheory.measure_univ
    calc P'.map Y
      _ = (μ'.prod μ').map ((fun x => b * x) ∘ Prod.snd) := rfl
      _ = (Measure.map Prod.snd (μ'.prod μ')).map (fun x => b * x) := by
          rw [MeasureTheory.Measure.map_map (measurable_const_mul b) measurable_snd]
      _ = (μ' Set.univ • μ').map (fun x => b * x) := by rw [MeasureTheory.Measure.map_snd_prod]
      _ = μ'.map (fun x => b * x) := by rw [h_prob, one_smul]
      _ = ProbabilityTheory.gaussianReal 0 (NNReal.mk (b ^ 2) (sq_nonneg b)) := by
          rw [ProbabilityTheory.gaussianReal_map_const_mul]
          simp only [mul_zero, mul_one]
      _ = ProbabilityTheory.gaussianReal 0 ⟨b^2, sq_nonneg b⟩ := by
          rw [show (NNReal.mk (b ^ 2) (sq_nonneg b)) = (⟨b ^ 2, sq_nonneg b⟩ : NNReal) by rfl]
  have hX_meas : Measurable X := (measurable_const_mul a).comp measurable_fst
  have hY_meas : Measurable Y := (measurable_const_mul b).comp measurable_snd
  have hX_law : ProbabilityTheory.HasLaw X
      (ProbabilityTheory.gaussianReal 0 ⟨a ^ 2, sq_nonneg a⟩) P' :=
    ⟨hX_meas.aemeasurable, hX⟩
  have hY_law : ProbabilityTheory.HasLaw Y
      (ProbabilityTheory.gaussianReal 0 ⟨b ^ 2, sq_nonneg b⟩) P' :=
    ⟨hY_meas.aemeasurable, hY⟩
  have h_sum := ProbabilityTheory.gaussianReal_add_gaussianReal_of_indepFun hXY hX_law hY_law
  have h_sum' : P'.map (fun z => a * z.1 + b * z.2) =
      ProbabilityTheory.gaussianReal 0 ⟨a^2 + b^2, by positivity⟩ := by
    have h_eq : X + Y = (fun z => a * z.1 + b * z.2) := by
      ext z
      simp only [Pi.add_apply, X, Y]
    have hvar :
        (⟨a ^ 2, sq_nonneg a⟩ : NNReal) + (⟨b ^ 2, sq_nonneg b⟩ : NNReal) =
          (⟨a ^ 2 + b ^ 2, by positivity⟩ : NNReal) := by
      ext
      rfl
    calc
      P'.map (fun z => a * z.1 + b * z.2)
          = P'.map (X + Y) := by rw [h_eq]
      _ = ProbabilityTheory.gaussianReal (0 + 0)
          ((⟨a ^ 2, sq_nonneg a⟩ : NNReal) +
            (⟨b ^ 2, sq_nonneg b⟩ : NNReal)) := h_sum
      _ = ProbabilityTheory.gaussianReal 0 ⟨a ^ 2 + b ^ 2, by positivity⟩ := by
        rw [add_zero, hvar]
  simpa using h_sum'

/-- Under `bivariateGaussian ρ`, `(X + Y)/2 ~ N(0, (1 + ρ)/2)`. -/
lemma bivariateGaussian_map_z1 (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1) :
    (bivariateGaussian ρ).map (fun p : ℝ × ℝ => (p.1 + p.2) / 2) =
      ProbabilityTheory.gaussianReal 0 ⟨(1 + ρ) / 2, by linarith⟩ := by
  -- Push forward through `gaussianCoupling` and use the linear combination lemma.
  unfold bivariateGaussian
  have h_comp :
      (fun p : ℝ × ℝ => (p.1 + p.2) / 2) ∘ gaussianCoupling ρ =
        fun z : ℝ × ℝ =>
          ((1 + ρ) / 2) * z.1 + (Real.sqrt (1 - ρ^2) / 2) * z.2 := by
    ext z
    simp [gaussianCoupling_apply, add_comm, div_eq_mul_inv]
    ring
  have h_meas : Measurable (fun p : ℝ × ℝ => (p.1 + p.2) / 2) := by fun_prop
  have h_cpl_meas : Measurable (gaussianCoupling ρ) := (gaussianCoupling ρ).measurable
  have h_map :
      MeasureTheory.Measure.map (fun p : ℝ × ℝ => (p.1 + p.2) / 2)
          (((ProbabilityTheory.gaussianReal 0 1).prod (ProbabilityTheory.gaussianReal 0 1)).map
            (gaussianCoupling ρ)) =
        MeasureTheory.Measure.map
          (fun z : ℝ × ℝ =>
            ((1 + ρ) / 2) * z.1 + (Real.sqrt (1 - ρ^2) / 2) * z.2)
          ((ProbabilityTheory.gaussianReal 0 1).prod (ProbabilityTheory.gaussianReal 0 1)) := by
    simpa [h_comp] using
      (MeasureTheory.Measure.map_map h_meas h_cpl_meas)
  have h_var : ((1 + ρ) / 2)^2 + (Real.sqrt (1 - ρ^2) / 2)^2 = (1 + ρ) / 2 := by
    have hρ2 : 0 ≤ 1 - ρ^2 := by nlinarith [hρ.2.le]
    field_simp
    rw [Real.sq_sqrt hρ2]
    ring
  calc
    (MeasureTheory.Measure.map (fun p : ℝ × ℝ => (p.1 + p.2) / 2)
        (((ProbabilityTheory.gaussianReal 0 1).prod (ProbabilityTheory.gaussianReal 0 1)).map
          (gaussianCoupling ρ)))
        = _ := h_map
    _ = ProbabilityTheory.gaussianReal 0
        ⟨((1 + ρ) / 2)^2 + (Real.sqrt (1 - ρ^2) / 2)^2, by positivity⟩ := by
          simpa using
            (gaussianLinearCombination_map (a := (1 + ρ) / 2)
              (b := Real.sqrt (1 - ρ^2) / 2))
    _ = ProbabilityTheory.gaussianReal 0 ⟨(1 + ρ) / 2, by linarith⟩ := by
          simp [h_var]

/-- Under `bivariateGaussian ρ`, `(X - Y)/2 ~ N(0, (1 - ρ)/2)`. -/
lemma bivariateGaussian_map_z2 (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1) :
    (bivariateGaussian ρ).map (fun p : ℝ × ℝ => (p.1 - p.2) / 2) =
      ProbabilityTheory.gaussianReal 0 ⟨(1 - ρ) / 2, by linarith⟩ := by
  -- As in `bivariateGaussian_map_z1`
  unfold bivariateGaussian
  have h_comp :
      (fun p : ℝ × ℝ => (p.1 - p.2) / 2) ∘ gaussianCoupling ρ =
        fun z : ℝ × ℝ =>
          ((1 - ρ) / 2) * z.1 + (-Real.sqrt (1 - ρ^2) / 2) * z.2 := by
    ext z
    simp [gaussianCoupling_apply, add_comm, sub_eq_add_neg,
      div_eq_mul_inv]
    ring
  have h_meas : Measurable (fun p : ℝ × ℝ => (p.1 - p.2) / 2) := by fun_prop
  have h_cpl_meas : Measurable (gaussianCoupling ρ) := (gaussianCoupling ρ).measurable
  have h_map :
      MeasureTheory.Measure.map (fun p : ℝ × ℝ => (p.1 - p.2) / 2)
          (((ProbabilityTheory.gaussianReal 0 1).prod (ProbabilityTheory.gaussianReal 0 1)).map
            (gaussianCoupling ρ)) =
        MeasureTheory.Measure.map
          (fun z : ℝ × ℝ =>
            ((1 - ρ) / 2) * z.1 + (-Real.sqrt (1 - ρ^2) / 2) * z.2)
          ((ProbabilityTheory.gaussianReal 0 1).prod (ProbabilityTheory.gaussianReal 0 1)) := by
    simpa [h_comp] using
      (MeasureTheory.Measure.map_map h_meas h_cpl_meas)
  have h_var : ((1 - ρ) / 2)^2 + (-Real.sqrt (1 - ρ^2) / 2)^2 = (1 - ρ) / 2 := by
    have hρ2 : 0 ≤ 1 - ρ^2 := by nlinarith [hρ.2.le]
    field_simp
    rw [Real.sq_sqrt hρ2]
    ring
  calc
    (MeasureTheory.Measure.map (fun p : ℝ × ℝ => (p.1 - p.2) / 2)
        (((ProbabilityTheory.gaussianReal 0 1).prod (ProbabilityTheory.gaussianReal 0 1)).map
          (gaussianCoupling ρ)))
        = _ := h_map
    _ = ProbabilityTheory.gaussianReal 0
        ⟨((1 - ρ) / 2)^2 + (-Real.sqrt (1 - ρ^2) / 2)^2, by positivity⟩ := by
          simpa using
            (gaussianLinearCombination_map (a := (1 - ρ) / 2)
              (b := -Real.sqrt (1 - ρ^2) / 2))
    _ = ProbabilityTheory.gaussianReal 0 ⟨(1 - ρ) / 2, by linarith⟩ := by
          simp [h_var]

set_option maxHeartbeats 900000
/-- For `0 < ρ < 1`, under `bivariateGaussian ρ` the pair `((X + Y)/2, (X - Y)/2)` has the product
law `N(0, (1 + ρ)/2) ⊗ N(0, (1 - ρ)/2)`. -/
lemma bivariateGaussian_map_z1z2 (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1) :
    (bivariateGaussian ρ).map (fun p : ℝ × ℝ => ((p.1 + p.2) / 2, (p.1 - p.2) / 2)) =
      (ProbabilityTheory.gaussianReal 0 ⟨(1 + ρ) / 2, by linarith⟩).prod
        (ProbabilityTheory.gaussianReal 0 ⟨(1 - ρ) / 2, by linarith⟩) := by
  -- `(Z₁, Z₂)` is a linear image of the independent pair `(z₁, z₂)`, hence Gaussian. Its
  -- covariance matrix is diagonal:
  --   Cov(Z₁,Z₁) = (1+ρ)/2,  Cov(Z₂,Z₂) = (1-ρ)/2,  Cov(Z₁,Z₂) = 0,
  -- so `ProbabilityTheory.IsGaussian.ext_covarianceBilinDual` identifies the joint law with
  -- the product law, which is centered Gaussian with the same covariances.
  classical
  let μ := ProbabilityTheory.gaussianReal 0 1
  let μ0 : Measure (ℝ × ℝ) := μ.prod μ
  let a : ℝ := (1 + ρ) / 2
  let b : ℝ := Real.sqrt (1 - ρ^2) / 2
  let c : ℝ := (1 - ρ) / 2
  let d : ℝ := -Real.sqrt (1 - ρ^2) / 2
  let L1 : (ℝ × ℝ) →L[ℝ] ℝ :=
    a • (ContinuousLinearMap.fst ℝ ℝ ℝ) +
      b • (ContinuousLinearMap.snd ℝ ℝ ℝ)
  let L2 : (ℝ × ℝ) →L[ℝ] ℝ :=
    c • (ContinuousLinearMap.fst ℝ ℝ ℝ) +
      d • (ContinuousLinearMap.snd ℝ ℝ ℝ)
  let L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := L1.prod L2
  have h_comp :
      (fun p : ℝ × ℝ => ((p.1 + p.2) / 2, (p.1 - p.2) / 2)) ∘ gaussianCoupling ρ =
        fun z : ℝ × ℝ => (L1 z, L2 z) := by
    ext z <;> simp [gaussianCoupling_apply, L1, L2, a, b, c, d, add_comm, sub_eq_add_neg, div_eq_mul_inv] <;> ring
  have h_map :
      (bivariateGaussian ρ).map (fun p : ℝ × ℝ => ((p.1 + p.2) / 2, (p.1 - p.2) / 2)) =
        μ0.map L := by
    unfold bivariateGaussian
    have h_meas :
        Measurable (fun p : ℝ × ℝ => ((p.1 + p.2) / 2, (p.1 - p.2) / 2)) := by fun_prop
    have h_meas_cpl : Measurable (gaussianCoupling ρ) := (gaussianCoupling ρ).measurable
    change
      MeasureTheory.Measure.map (fun p : ℝ × ℝ => ((p.1 + p.2) / 2, (p.1 - p.2) / 2))
          (MeasureTheory.Measure.map (gaussianCoupling ρ) μ0) =
        MeasureTheory.Measure.map (fun z : ℝ × ℝ => (L1 z, L2 z)) μ0
    simpa [h_comp] using (MeasureTheory.Measure.map_map h_meas h_meas_cpl)
  -- Both measures are centered Gaussians with the same covariance.
  have hμ0_gauss : ProbabilityTheory.IsGaussian μ0 := inferInstance
  have hμ_gauss : ProbabilityTheory.IsGaussian (μ0.map L) := inferInstance
  let ν₁ := ProbabilityTheory.gaussianReal 0 (NNReal.mk ((1 + ρ) / 2) (by linarith))
  let ν₂ := ProbabilityTheory.gaussianReal 0 (NNReal.mk ((1 - ρ) / 2) (by linarith))
  have : ProbabilityTheory.IsGaussian ν₁ := by
    dsimp [ν₁]
    infer_instance
  have : ProbabilityTheory.IsGaussian ν₂ := by
    dsimp [ν₂]
    infer_instance
  have hν_gauss :
      ProbabilityTheory.IsGaussian
        ((ProbabilityTheory.gaussianReal 0 (NNReal.mk ((1 + ρ) / 2) (by linarith))).prod
          (ProbabilityTheory.gaussianReal 0 (NNReal.mk ((1 - ρ) / 2) (by linarith)))) :=
    inferInstance
  -- Both means are zero.
  have h_mean_μ0 : ∫ x, x ∂μ0 = (0 : ℝ × ℝ) := by
    have h1 : Integrable (fun x : ℝ => x) μ :=
      memLp_one_iff_integrable.mp
        (@ProbabilityTheory.memLp_id_gaussianReal (0 : ℝ) (1 : NNReal) (1 : NNReal))
    have h_int : Integrable (fun z : ℝ × ℝ => z) μ0 :=
      Integrable.prodMk (h1.comp_fst μ) (h1.comp_snd μ)
    rw [Prod.ext_iff]
    simp only [Prod.fst_zero, Prod.snd_zero]
    constructor
    · rw [fst_integral h_int]
      simp only [μ0, μ]
      have : ∫ (z : ℝ × ℝ), z.1 ∂μ.prod μ = μ.real Set.univ • ∫ x, x ∂μ :=
        MeasureTheory.integral_fun_fst (fun x => x)
      rw [this, ProbabilityTheory.integral_id_gaussianReal, smul_zero]
    · rw [snd_integral h_int]
      simp only [μ0, μ]
      have : ∫ (z : ℝ × ℝ), z.2 ∂μ.prod μ = μ.real Set.univ • ∫ x, x ∂μ :=
        MeasureTheory.integral_fun_snd (fun x => x)
      rw [this, ProbabilityTheory.integral_id_gaussianReal, smul_zero]
  have h_mean_μ : ∫ x, x ∂(μ0.map L) = (0 : ℝ × ℝ) := by
    have h1 : Integrable (fun x : ℝ => x) μ :=
      memLp_one_iff_integrable.mp
        (@ProbabilityTheory.memLp_id_gaussianReal (0 : ℝ) (1 : NNReal) (1 : NNReal))
    have h_int : Integrable (fun z : ℝ × ℝ => z) μ0 :=
      Integrable.prodMk (h1.comp_fst μ) (h1.comp_snd μ)
    have h_eq : ∫ x, x ∂(μ0.map L) = ∫ z, L z ∂μ0 :=
      MeasureTheory.integral_map L.continuous.measurable.aemeasurable aestronglyMeasurable_id
    rw [h_eq]
    rw [ContinuousLinearMap.integral_comp_comm L h_int]
    simp only [h_mean_μ0, L.map_zero]
  have h_mean_ν :
      ∫ x, x ∂((ProbabilityTheory.gaussianReal 0
          (NNReal.mk ((1 + ρ) / 2) (by linarith))).prod
        (ProbabilityTheory.gaussianReal 0
          (NNReal.mk ((1 - ρ) / 2) (by linarith)))) = (0 : ℝ × ℝ) := by
    let μ₁ := ProbabilityTheory.gaussianReal 0
      (NNReal.mk ((1 + ρ) / 2) (by linarith))
    let μ₂ := ProbabilityTheory.gaussianReal 0
      (NNReal.mk ((1 - ρ) / 2) (by linarith))
    let : IsProbabilityMeasure μ₁ := by
      dsimp [μ₁]
      infer_instance
    let : IsProbabilityMeasure μ₂ := by
      dsimp [μ₂]
      infer_instance
    have h1 : Integrable (fun x : ℝ => x) μ₁ :=
      memLp_one_iff_integrable.mp
        (@ProbabilityTheory.memLp_id_gaussianReal (0 : ℝ)
          (NNReal.mk ((1 + ρ) / 2) (by linarith)) (1 : NNReal))
    have h2 : Integrable (fun x : ℝ => x) μ₂ :=
      memLp_one_iff_integrable.mp
        (@ProbabilityTheory.memLp_id_gaussianReal (0 : ℝ)
          (NNReal.mk ((1 - ρ) / 2) (by linarith)) (1 : NNReal))
    have h_int : Integrable (fun z : ℝ × ℝ => z) (μ₁.prod μ₂) :=
      Integrable.prodMk (h1.comp_fst μ₂) (h2.comp_snd μ₁)
    rw [Prod.ext_iff]
    simp only [Prod.fst_zero, Prod.snd_zero]
    constructor
    · rw [fst_integral h_int]
      have : ∫ (z : ℝ × ℝ), z.1 ∂μ₁.prod μ₂ = μ₂.real Set.univ • ∫ x, x ∂μ₁ :=
        MeasureTheory.integral_fun_fst (fun x => x)
      have hmean1 : ∫ x, x ∂μ₁ = 0 := by
        dsimp [μ₁]
        rw [ProbabilityTheory.integral_id_gaussianReal]
      rw [this, hmean1, smul_zero]
    · rw [snd_integral h_int]
      have : ∫ (z : ℝ × ℝ), z.2 ∂μ₁.prod μ₂ = μ₁.real Set.univ • ∫ x, x ∂μ₂ :=
        MeasureTheory.integral_fun_snd (fun x => x)
      have hmean2 : ∫ x, x ∂μ₂ = 0 := by
        dsimp [μ₂]
        rw [ProbabilityTheory.integral_id_gaussianReal]
      rw [this, hmean2, smul_zero]
  -- Covariance between linear combinations of independent standard Gaussians.
  have h_cov_lin :
      ∀ (α β γ δ : ℝ),
        ProbabilityTheory.covariance (fun p : ℝ × ℝ => α * p.1 + β * p.2)
          (fun p : ℝ × ℝ => γ * p.1 + δ * p.2) μ0 = α * γ + β * δ := by
    intro α β γ δ
    let X : ℝ × ℝ → ℝ := fun p => p.1
    let Y : ℝ × ℝ → ℝ := fun p => p.2
    have hX : MemLp X 2 μ0 := by
      have h : MemLp (fun x : ℝ => x) 2 μ := by
        change MemLp id 2 μ
        exact ProbabilityTheory.memLp_id_gaussianReal (μ := 0) (v := (1 : NNReal))
          (p := (2 : NNReal))
      simpa [X, μ0, μ] using h.comp_fst μ
    have hY : MemLp Y 2 μ0 := by
      have h : MemLp (fun x : ℝ => x) 2 μ := by
        change MemLp id 2 μ
        exact ProbabilityTheory.memLp_id_gaussianReal (μ := 0) (v := (1 : NNReal))
          (p := (2 : NNReal))
      simpa [Y, μ0, μ] using h.comp_snd μ
    have hXY : ProbabilityTheory.covariance X Y μ0 = 0 := by
      -- The coordinates are independent and centered, so `E[XY] = E[X] E[Y] = 0`.
      simp only [ProbabilityTheory.covariance, X, Y]
      have h_int1 : Integrable (fun x : ℝ => x) μ :=
        memLp_one_iff_integrable.mp
          (@ProbabilityTheory.memLp_id_gaussianReal (0 : ℝ) (1 : NNReal) (1 : NNReal))
      have h1 : ∫ p : ℝ × ℝ, p.1 ∂μ0 = 0 := by
        simp only [μ0, μ]
        have : ∫ (z : ℝ × ℝ), z.1 ∂(ProbabilityTheory.gaussianReal 0 1).prod
            (ProbabilityTheory.gaussianReal 0 1) =
            (ProbabilityTheory.gaussianReal 0 1).real Set.univ •
              ∫ x, x ∂(ProbabilityTheory.gaussianReal 0 1) :=
          MeasureTheory.integral_fun_fst (fun x => x)
        rw [this, ProbabilityTheory.integral_id_gaussianReal, smul_zero]
      have h2 : ∫ p : ℝ × ℝ, p.2 ∂μ0 = 0 := by
        simp only [μ0, μ]
        have : ∫ (z : ℝ × ℝ), z.2 ∂(ProbabilityTheory.gaussianReal 0 1).prod
            (ProbabilityTheory.gaussianReal 0 1) =
            (ProbabilityTheory.gaussianReal 0 1).real Set.univ •
              ∫ x, x ∂(ProbabilityTheory.gaussianReal 0 1) :=
          MeasureTheory.integral_fun_snd (fun x => x)
        rw [this, ProbabilityTheory.integral_id_gaussianReal, smul_zero]
      -- E[XY] = E[X]E[Y] for product measure (independence)
      have hprod : ∫ p : ℝ × ℝ, p.1 * p.2 ∂μ0 =
          (∫ x, x ∂μ) * (∫ y, y ∂μ) := by
        simp only [μ0, μ]
        exact MeasureTheory.integral_prod_mul (fun x => x) (fun x => x)
      simp only [h1, h2, hprod, μ, ProbabilityTheory.integral_id_gaussianReal, mul_zero, sub_zero]
    have hXX : ProbabilityTheory.covariance X X μ0 = 1 := by
      have h_var : ProbabilityTheory.variance X μ0 = 1 := by
        have h_var' : ProbabilityTheory.variance X μ0 = ProbabilityTheory.variance id μ := by
          have hp : MeasureTheory.MeasurePreserving Prod.fst (μ.prod μ) μ :=
            MeasureTheory.measurePreserving_fst (μ := μ) (ν := μ)
          exact hp.variance_fun_comp (f := id) measurable_id.aemeasurable
        rw [h_var', ProbabilityTheory.variance_id_gaussianReal]; norm_cast
      simpa only [ProbabilityTheory.covariance_self hX.aemeasurable] using h_var
    have hYY : ProbabilityTheory.covariance Y Y μ0 = 1 := by
      have h_var : ProbabilityTheory.variance Y μ0 = 1 := by
        have h_var' : ProbabilityTheory.variance Y μ0 = ProbabilityTheory.variance id μ := by
          have hp : MeasureTheory.MeasurePreserving Prod.snd (μ.prod μ) μ :=
            MeasureTheory.measurePreserving_snd (μ := μ) (ν := μ)
          exact hp.variance_fun_comp (f := id) measurable_id.aemeasurable
        rw [h_var', ProbabilityTheory.variance_id_gaussianReal]; norm_cast
      simpa only [ProbabilityTheory.covariance_self hY.aemeasurable] using h_var
    -- expand covariance using bilinearity
    have hα : MemLp (fun p => α * X p) 2 μ0 := hX.const_mul α
    have hβ : MemLp (fun p => β * Y p) 2 μ0 := hY.const_mul β
    have hγ : MemLp (fun p => γ * X p) 2 μ0 := hX.const_mul γ
    have hδ : MemLp (fun p => δ * Y p) 2 μ0 := hY.const_mul δ
    have hYX : ProbabilityTheory.covariance Y X μ0 = 0 := by
      rw [ProbabilityTheory.covariance_comm]; exact hXY
    calc
      ProbabilityTheory.covariance (fun p => α * X p + β * Y p) (fun p => γ * X p + δ * Y p) μ0
          = ProbabilityTheory.covariance (fun p => α * X p) (fun p => γ * X p + δ * Y p) μ0 +
              ProbabilityTheory.covariance (fun p => β * Y p) (fun p => γ * X p + δ * Y p) μ0 := by
                change
                  ProbabilityTheory.covariance
                      ((fun p => α * X p) + fun p => β * Y p)
                      ((fun p => γ * X p) + fun p => δ * Y p) μ0 =
                    ProbabilityTheory.covariance (fun p => α * X p)
                        ((fun p => γ * X p) + fun p => δ * Y p) μ0 +
                      ProbabilityTheory.covariance (fun p => β * Y p)
                        ((fun p => γ * X p) + fun p => δ * Y p) μ0
                exact ProbabilityTheory.covariance_add_left (μ := μ0) hα hβ (hγ.add hδ)
      _ = (ProbabilityTheory.covariance (fun p => α * X p) (fun p => γ * X p) μ0 +
              ProbabilityTheory.covariance (fun p => α * X p) (fun p => δ * Y p) μ0) +
          (ProbabilityTheory.covariance (fun p => β * Y p) (fun p => γ * X p) μ0 +
              ProbabilityTheory.covariance (fun p => β * Y p) (fun p => δ * Y p) μ0) := by
            have eq1 : ProbabilityTheory.covariance (fun p => α * X p) (fun p => γ * X p + δ * Y p) μ0 =
                ProbabilityTheory.covariance (fun p => α * X p) (fun p => γ * X p) μ0 +
                ProbabilityTheory.covariance (fun p => α * X p) (fun p => δ * Y p) μ0 := by
              change
                ProbabilityTheory.covariance (fun p => α * X p)
                    ((fun p => γ * X p) + fun p => δ * Y p) μ0 =
                  ProbabilityTheory.covariance (fun p => α * X p) (fun p => γ * X p) μ0 +
                    ProbabilityTheory.covariance (fun p => α * X p) (fun p => δ * Y p) μ0
              exact ProbabilityTheory.covariance_add_right hα hγ hδ
            have eq2 : ProbabilityTheory.covariance (fun p => β * Y p) (fun p => γ * X p + δ * Y p) μ0 =
                ProbabilityTheory.covariance (fun p => β * Y p) (fun p => γ * X p) μ0 +
                ProbabilityTheory.covariance (fun p => β * Y p) (fun p => δ * Y p) μ0 := by
              change
                ProbabilityTheory.covariance (fun p => β * Y p)
                    ((fun p => γ * X p) + fun p => δ * Y p) μ0 =
                  ProbabilityTheory.covariance (fun p => β * Y p) (fun p => γ * X p) μ0 +
                    ProbabilityTheory.covariance (fun p => β * Y p) (fun p => δ * Y p) μ0
              exact ProbabilityTheory.covariance_add_right hβ hγ hδ
            rw [eq1, eq2]
      _ = α * γ * ProbabilityTheory.covariance X X μ0 + α * δ * ProbabilityTheory.covariance X Y μ0 +
            (β * γ * ProbabilityTheory.covariance Y X μ0 + β * δ * ProbabilityTheory.covariance Y Y μ0) := by
            simp only [ProbabilityTheory.covariance_const_mul_left,
              ProbabilityTheory.covariance_const_mul_right]
            ring
      _ = α * γ + β * δ := by
            simp only [hXY, hXX, hYY, hYX, mul_zero, add_zero, mul_one, zero_add]
  -- Covariance entries for the (Z₁,Z₂) measure.
  have h_cov_e1e1 : ProbabilityTheory.variance (fun z : ℝ × ℝ => a * z.1 + b * z.2) μ0 =
      (1 + ρ) / 2 := by
    have hf_meas : AEMeasurable (fun z : ℝ × ℝ => a * z.1 + b * z.2) μ0 := by fun_prop
    rw [← ProbabilityTheory.covariance_self hf_meas]
    rw [h_cov_lin a b a b]
    -- `a² + b² = (1 + ρ)/2` for `a = (1 + ρ)/2`, `b = √(1 - ρ²)/2`
    simp only [a, b]
    have h_sqrt_sq : Real.sqrt (1 - ρ^2) ^ 2 = 1 - ρ^2 :=
      Real.sq_sqrt (by nlinarith [sq_nonneg ρ, hρ.2] : 0 ≤ 1 - ρ^2)
    field_simp
    rw [h_sqrt_sq]
    ring
  -- Similarly for Z₂
  have h_cov_e2e2 : ProbabilityTheory.variance (fun z : ℝ × ℝ => c * z.1 + d * z.2) μ0 =
      (1 - ρ) / 2 := by
    have hf_meas : AEMeasurable (fun z : ℝ × ℝ => c * z.1 + d * z.2) μ0 := by fun_prop
    rw [← ProbabilityTheory.covariance_self hf_meas]
    rw [h_cov_lin c d c d]
    simp only [c, d]
    have h_sqrt_sq : Real.sqrt (1 - ρ^2) ^ 2 = 1 - ρ^2 :=
      Real.sq_sqrt (by nlinarith [sq_nonneg ρ, hρ.2] : 0 ≤ 1 - ρ^2)
    field_simp
    rw [h_sqrt_sq]
    ring
  -- Cross-covariance: Cov(Z₁, Z₂) = 0
  have h_cov_e1e2 : ProbabilityTheory.covariance (fun z : ℝ × ℝ => a * z.1 + b * z.2)
      (fun z : ℝ × ℝ => c * z.1 + d * z.2) μ0 = 0 := by
    rw [h_cov_lin a b c d]
    -- `a * c + b * d = 0`:
    -- a * c = ((1+ρ)/2) * ((1-ρ)/2) = (1-ρ²)/4
    -- b * d = (√(1-ρ²)/2) * (-√(1-ρ²)/2) = -(1-ρ²)/4
    have h_pos : 0 ≤ 1 - ρ^2 := by
      have h1 : ρ^2 < 1 := by nlinarith [sq_nonneg ρ, sq_nonneg (1 - ρ)]
      linarith
    have h_sq : Real.sqrt (1 - ρ^2) ^ 2 = 1 - ρ^2 := Real.sq_sqrt h_pos
    simp only [a, b, c, d]
    rw [show Real.sqrt (1 - ρ^2) / 2 * (-Real.sqrt (1 - ρ^2) / 2) =
        -(Real.sqrt (1 - ρ^2) ^ 2) / 4 by ring, h_sq]
    ring
  -- Both laws are centered Gaussians; compare their covariances with
  -- `IsGaussian.ext_covarianceBilinDual`.
  have : (μ0.map L) =
      (ProbabilityTheory.gaussianReal 0 ⟨(1 + ρ) / 2, by linarith⟩).prod
        (ProbabilityTheory.gaussianReal 0 ⟨(1 - ρ) / 2, by linarith⟩) := by
    let v₁ : NNReal := ⟨(1 + ρ) / 2, by linarith⟩
    let v₂ : NNReal := ⟨(1 - ρ) / 2, by linarith⟩
    let ν := (ProbabilityTheory.gaussianReal 0 v₁).prod (ProbabilityTheory.gaussianReal 0 v₂)
    have : ProbabilityTheory.IsGaussian (μ0.map L) := hμ_gauss
    have : ProbabilityTheory.IsGaussian ν := hν_gauss
    refine ProbabilityTheory.IsGaussian.ext_covarianceBilinDual ?hm ?hcov
    · -- Means are equal (both zero)
      change (∫ x, id x ∂(μ0.map L)) = (∫ x, id x ∂ν)
      simp only [id, h_mean_μ, ν]
      exact h_mean_ν.symm
    · -- Covariances
      apply ContinuousLinearMap.ext; intro K
      apply ContinuousLinearMap.ext; intro K'
      -- Write `K = k₁ π₁ + k₂ π₂` with `k₁ = K(1,0)`, `k₂ = K(0,1)`, and likewise `K'`.
      rw [ProbabilityTheory.covarianceBilinDual_eq_covariance,
          ProbabilityTheory.covarianceBilinDual_eq_covariance]
      rotate_left
      · exact ProbabilityTheory.IsGaussian.memLp_two_id
      · exact ProbabilityTheory.IsGaussian.memLp_two_id
      let k₁ := K (1, 0)
      let k₂ := K (0, 1)
      let k₁' := K' (1, 0)
      let k₂' := K' (0, 1)
      have hK_eq : ∀ z : ℝ × ℝ, K z = k₁ * z.1 + k₂ * z.2 := by
        intro ⟨x, y⟩
        have : K (x, y) = K ((x, 0) + (0, y)) := by simp
        rw [this, K.map_add]
        have h1 : K (x, 0) = K (x • (1, 0)) := by simp
        have h2 : K (0, y) = K (y • (0, 1)) := by simp
        rw [h1, h2, K.map_smul, K.map_smul]
        simp [k₁, k₂, smul_eq_mul]; ring
      have hK'_eq : ∀ z : ℝ × ℝ, K' z = k₁' * z.1 + k₂' * z.2 := by
        intro ⟨x, y⟩
        have : K' (x, y) = K' ((x, 0) + (0, y)) := by simp
        rw [this, K'.map_add]
        have h1 : K' (x, 0) = K' (x • (1, 0)) := by simp
        have h2 : K' (0, y) = K' (y • (0, 1)) := by simp
        rw [h1, h2, K'.map_smul, K'.map_smul]
        simp [k₁', k₂', smul_eq_mul]; ring
      -- Covariance on μ0.map L
      have h_cov_mapL : ProbabilityTheory.covariance (fun z => K z) (fun z => K' z) (μ0.map L) =
          k₁ * k₁' * ((1 + ρ) / 2) + k₂ * k₂' * ((1 - ρ) / 2) := by
        simp_rw [hK_eq, hK'_eq]
        rw [ProbabilityTheory.covariance_map (by fun_prop) (by fun_prop) (by fun_prop)]
        have h1 : (fun z : ℝ × ℝ => k₁ * z.1 + k₂ * z.2) ∘ L =
            fun z => (k₁ * a + k₂ * c) * z.1 + (k₁ * b + k₂ * d) * z.2 := by
          ext ⟨x, y⟩; simp [L, L1, L2, a, b, c, d]; ring
        have h2 : (fun z : ℝ × ℝ => k₁' * z.1 + k₂' * z.2) ∘ L =
            fun z => (k₁' * a + k₂' * c) * z.1 + (k₁' * b + k₂' * d) * z.2 := by
          ext ⟨x, y⟩; simp [L, L1, L2, a, b, c, d]; ring
        rw [h1, h2, h_cov_lin]
        simp only [a, b, c, d]
        have h_sqrt_sq : Real.sqrt (1 - ρ^2) ^ 2 = 1 - ρ^2 := by
          apply Real.sq_sqrt; nlinarith [sq_nonneg ρ, sq_nonneg (1 - ρ)]
        field_simp
        rw [h_sqrt_sq]
        ring
      -- Covariance on ν (product of independent Gaussians)
      -- Cov(k₁X₁+k₂X₂, k₁'X₁+k₂'X₂) = k₁k₁'Var(X₁) + k₂k₂'Var(X₂)
      -- because cross terms Cov(X₁,X₂) = 0 by independence
      have h_cov_ν : ProbabilityTheory.covariance (fun z => K z) (fun z => K' z) ν =
          k₁ * k₁' * v₁ + k₂ * k₂' * v₂ := by
        simp_rw [hK_eq, hK'_eq]
        simp only [ν]
        have h_memLp_v1 : MeasureTheory.MemLp id 2 (ProbabilityTheory.gaussianReal 0 v₁) :=
          ProbabilityTheory.memLp_id_gaussianReal 2
        have h_memLp_v2 : MeasureTheory.MemLp id 2 (ProbabilityTheory.gaussianReal 0 v₂) :=
          ProbabilityTheory.memLp_id_gaussianReal 2
        have h_memLp_fst : MeasureTheory.MemLp (fun z : ℝ × ℝ => z.1) 2
            ((ProbabilityTheory.gaussianReal 0 v₁).prod (ProbabilityTheory.gaussianReal 0 v₂)) :=
          h_memLp_v1.comp_fst _
        have h_memLp_snd : MeasureTheory.MemLp (fun z : ℝ × ℝ => z.2) 2
            ((ProbabilityTheory.gaussianReal 0 v₁).prod (ProbabilityTheory.gaussianReal 0 v₂)) :=
          h_memLp_v2.comp_snd _
        have h_memLp_k1fst : MeasureTheory.MemLp (fun z : ℝ × ℝ => k₁ * z.1) 2
            ((ProbabilityTheory.gaussianReal 0 v₁).prod (ProbabilityTheory.gaussianReal 0 v₂)) :=
          h_memLp_fst.const_smul k₁
        have h_memLp_k2snd : MeasureTheory.MemLp (fun z : ℝ × ℝ => k₂ * z.2) 2
            ((ProbabilityTheory.gaussianReal 0 v₁).prod (ProbabilityTheory.gaussianReal 0 v₂)) :=
          h_memLp_snd.const_smul k₂
        have h_memLp_k1'fst : MeasureTheory.MemLp (fun z : ℝ × ℝ => k₁' * z.1) 2
            ((ProbabilityTheory.gaussianReal 0 v₁).prod (ProbabilityTheory.gaussianReal 0 v₂)) :=
          h_memLp_fst.const_smul k₁'
        have h_memLp_k2'snd : MeasureTheory.MemLp (fun z : ℝ × ℝ => k₂' * z.2) 2
            ((ProbabilityTheory.gaussianReal 0 v₁).prod (ProbabilityTheory.gaussianReal 0 v₂)) :=
          h_memLp_snd.const_smul k₂'
        have h_memLp_sum' : MeasureTheory.MemLp (fun z : ℝ × ℝ => k₁' * z.1 + k₂' * z.2) 2
            ((ProbabilityTheory.gaussianReal 0 v₁).prod (ProbabilityTheory.gaussianReal 0 v₂)) :=
          h_memLp_k1'fst.add h_memLp_k2'snd
        -- Expand covariance bilinearly
        have h_eq1 : (fun z : ℝ × ℝ => k₁ * z.1 + k₂ * z.2) =
            (fun z => k₁ * z.1) + (fun z => k₂ * z.2) := rfl
        have h_eq2 : (fun z : ℝ × ℝ => k₁' * z.1 + k₂' * z.2) =
            (fun z => k₁' * z.1) + (fun z => k₂' * z.2) := rfl
        rw [h_eq1, h_eq2]
        rw [ProbabilityTheory.covariance_add_left h_memLp_k1fst h_memLp_k2snd
            (h_memLp_k1'fst.add h_memLp_k2'snd)]
        rw [ProbabilityTheory.covariance_const_mul_left, ProbabilityTheory.covariance_const_mul_left]
        rw [ProbabilityTheory.covariance_add_right h_memLp_fst h_memLp_k1'fst h_memLp_k2'snd]
        rw [ProbabilityTheory.covariance_add_right h_memLp_snd h_memLp_k1'fst h_memLp_k2'snd]
        rw [ProbabilityTheory.covariance_const_mul_right, ProbabilityTheory.covariance_const_mul_right,
            ProbabilityTheory.covariance_const_mul_right, ProbabilityTheory.covariance_const_mul_right]
        -- Cross terms are zero by independence: Cov(z.1, z.2) = 0
        have h_cross12 : ProbabilityTheory.covariance (fun z : ℝ × ℝ => z.1) (fun z => z.2)
            ((ProbabilityTheory.gaussianReal 0 v₁).prod (ProbabilityTheory.gaussianReal 0 v₂)) = 0 :=
          ProbabilityTheory.covariance_fst_snd_prod (X := id) (Y := id) h_memLp_v1 h_memLp_v2
        have h_cross21 : ProbabilityTheory.covariance (fun z : ℝ × ℝ => z.2) (fun z => z.1)
            ((ProbabilityTheory.gaussianReal 0 v₁).prod (ProbabilityTheory.gaussianReal 0 v₂)) = 0 := by
          rw [ProbabilityTheory.covariance_comm]; exact h_cross12
        -- Diagonal terms: Cov(z.1, z.1) = Var(z.1) = v₁, Cov(z.2, z.2) = Var(z.2) = v₂
        have h_var1 : ProbabilityTheory.covariance (fun z : ℝ × ℝ => z.1) (fun z => z.1)
            ((ProbabilityTheory.gaussianReal 0 v₁).prod (ProbabilityTheory.gaussianReal 0 v₂)) = v₁ := by
          rw [ProbabilityTheory.covariance_self h_memLp_fst.aemeasurable]
          change ProbabilityTheory.variance (fun ω : ℝ × ℝ => id ω.1)
              ((ProbabilityTheory.gaussianReal 0 v₁).prod (ProbabilityTheory.gaussianReal 0 v₂)) =
            v₁
          rw [MeasureTheory.MeasurePreserving.variance_fun_comp
            MeasureTheory.measurePreserving_fst
            (by fun_prop : AEMeasurable id (ProbabilityTheory.gaussianReal 0 v₁))]
          exact ProbabilityTheory.variance_id_gaussianReal
        have h_var2 : ProbabilityTheory.covariance (fun z : ℝ × ℝ => z.2) (fun z => z.2)
            ((ProbabilityTheory.gaussianReal 0 v₁).prod (ProbabilityTheory.gaussianReal 0 v₂)) = v₂ := by
          rw [ProbabilityTheory.covariance_self h_memLp_snd.aemeasurable]
          change ProbabilityTheory.variance (fun ω : ℝ × ℝ => id ω.2)
              ((ProbabilityTheory.gaussianReal 0 v₁).prod (ProbabilityTheory.gaussianReal 0 v₂)) =
            v₂
          rw [MeasureTheory.MeasurePreserving.variance_fun_comp
            MeasureTheory.measurePreserving_snd
            (by fun_prop : AEMeasurable id (ProbabilityTheory.gaussianReal 0 v₂))]
          exact ProbabilityTheory.variance_id_gaussianReal
        simp only [h_var1, h_var2, h_cross12, h_cross21, mul_zero, add_zero]
        ring
      rw [h_cov_mapL, h_cov_ν]
      change
        k₁ * k₁' * ((1 + ρ) / 2) + k₂ * k₂' * ((1 - ρ) / 2) =
          k₁ * k₁' * ((1 + ρ) / 2) + k₂ * k₂' * ((1 - ρ) / 2)
      rfl
  simpa [h_map] using this

/-- The standard Gaussian product measure is invariant under `x ↦ -x`. -/
lemma gaussian_pi_map_neg (n : ℕ) :
    (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)).map
        (fun x : Fin n → ℝ => fun i => -x i) =
      MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1) := by
  classical
  have h_map :
      (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)).map
          (fun x : Fin n → ℝ => fun i => -x i) =
        MeasureTheory.Measure.pi
          (fun _ : Fin n =>
            (ProbabilityTheory.gaussianReal 0 1).map (fun x : ℝ => -x)) := by
    have h_meas : ∀ _ : Fin n, AEMeasurable (fun x : ℝ => -x)
        (ProbabilityTheory.gaussianReal 0 1) := by
      intro _; exact (measurable_neg : Measurable (fun x : ℝ => -x)).aemeasurable
    simpa using
      (Measure.pi_map_pi (μ := fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
        (f := fun _ : Fin n => fun x : ℝ => -x) h_meas)
  simpa [ProbabilityTheory.gaussianReal_map_neg] using h_map

/-- The standard Gaussian product measure on `Fin n → ℝ` is invariant under negation. -/
instance gaussian_pi_isNegInvariant (n : ℕ) :
    MeasureTheory.Measure.IsNegInvariant
      (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) := by
  refine ⟨?_⟩
  -- `Measure.neg` is `Measure.map Neg.neg`.
  change
    (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)).map
        (fun x : Fin n → ℝ => fun i => -x i) =
      MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
  exact gaussian_pi_map_neg n

/-- For measurable odd `g`, `μ{g ≥ t} = μ{g ≤ -t}` under the standard Gaussian product measure. -/
lemma gaussian_pi_measure_ge_eq_measure_le_neg {n : ℕ}
    (g : (Fin n → ℝ) → ℝ) (t : ℝ)
    (hg_meas : Measurable g) (hg_odd : ∀ x, g (-x) = -g x) :
    (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1))
        {x | g x ≥ t} =
      (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1))
        {x | g x ≤ -t} := by
  let μn := MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
  have h_meas_ge : MeasurableSet {x | g x ≥ t} :=
    measurableSet_le measurable_const hg_meas
  have h_map_neg : (μn.map (fun x : Fin n → ℝ => -x)) = μn :=
    gaussian_pi_map_neg n
  have h_meas_neg : Measurable (fun x : Fin n → ℝ => -x) := by fun_prop
  have h_map_apply :
      (μn.map (fun x : Fin n → ℝ => -x)) {x | g x ≥ t} =
        μn ((fun x : Fin n → ℝ => -x) ⁻¹' {x | g x ≥ t}) :=
    Measure.map_apply h_meas_neg h_meas_ge
  have h_preimage : (fun x : Fin n → ℝ => -x) ⁻¹' {x | g x ≥ t} = {x | g (-x) ≥ t} := rfl
  have h_eq_sets : {x | g (-x) ≥ t} = {x | g x ≤ -t} := by
    ext x
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro hx
      have h1 : g (-x) = -g x := hg_odd x
      rw [h1] at hx
      linarith
    · intro hx
      have h1 : g (-x) = -g x := hg_odd x
      rw [h1]
      linarith
  calc
    μn {x | g x ≥ t}
        = (μn.map (fun x : Fin n → ℝ => -x)) {x | g x ≥ t} := by rw [h_map_neg]
    _ = μn ((fun x : Fin n → ℝ => -x) ⁻¹' {x | g x ≥ t}) := h_map_apply
    _ = μn {x | g (-x) ≥ t} := by rw [h_preimage]
    _ = μn {x | g x ≤ -t} := by rw [h_eq_sets]

/-- For measurable odd `g` and `t > 0`, `μ{g ≥ t} ≤ (1/2) μ{|g| ≥ t}` under the standard
Gaussian product measure. -/
lemma gaussian_pi_tail_bound_odd {n : ℕ}
    (g : (Fin n → ℝ) → ℝ) (t : ℝ) (ht : 0 < t)
    (hg_meas : Measurable g) (hg_odd : ∀ x, g (-x) = -g x) :
    (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1))
        {x | g x ≥ t} ≤
      (1 / 2) *
        (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1))
          {x | |g x| ≥ t} := by
  let μn := MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
  have h_eq :
      μn {x | g x ≥ t} = μn {x | g x ≤ -t} :=
    gaussian_pi_measure_ge_eq_measure_le_neg g t hg_meas hg_odd
  have h_disjoint : Disjoint {x | g x ≥ t} {x | g x ≤ -t} := by
    refine Set.disjoint_left.2 ?_
    intro x hxA hxB
    simp only [Set.mem_ofPred_eq] at hxA hxB
    have h1 : t ≤ g x := hxA
    have h2 : g x ≤ -t := hxB
    linarith
  have h_subset : {x | g x ≥ t} ∪ {x | g x ≤ -t} ⊆ {x | |g x| ≥ t} := by
    intro x hx
    rcases hx with hx | hx
    · have : |g x| ≥ t := by
        have : g x ≥ t := hx
        have h_abs : |g x| = g x := abs_of_nonneg (le_trans ht.le this)
        simpa [h_abs] using this
      exact this
    · have : |g x| ≥ t := by
        have : g x ≤ -t := hx
        have h_abs : |g x| = -g x := abs_of_nonpos (le_trans this (by linarith [ht]))
        have : -g x ≥ t := by linarith
        simpa [h_abs] using this
      exact this
  have h_union_le : μn ({x | g x ≥ t} ∪ {x | g x ≤ -t}) ≤ μn {x | |g x| ≥ t} :=
    MeasureTheory.measure_mono h_subset
  have h_meas_ge : MeasurableSet {x | g x ≥ t} :=
    measurableSet_le measurable_const hg_meas
  have h_meas_le : MeasurableSet {x | g x ≤ -t} :=
    measurableSet_le hg_meas measurable_const
  have h_union_eq :
      μn ({x | g x ≥ t} ∪ {x | g x ≤ -t}) =
        μn {x | g x ≥ t} + μn {x | g x ≤ -t} :=
    MeasureTheory.measure_union h_disjoint h_meas_le
  have h_sum : μn {x | g x ≥ t} + μn {x | g x ≤ -t} ≤ μn {x | |g x| ≥ t} := by
    rw [← h_union_eq]; exact h_union_le
  -- Since μn {x | g x ≤ -t} = μn {x | g x ≥ t}, we have 2 * μn {x | g x ≥ t} ≤ ...
  have h_two : 2 * μn {x | g x ≥ t} ≤ μn {x | |g x| ≥ t} := by
    have h1 : 2 * μn {x | g x ≥ t} = μn {x | g x ≥ t} + μn {x | g x ≥ t} := two_mul _
    have h2 : μn {x | g x ≥ t} + μn {x | g x ≥ t} = μn {x | g x ≥ t} + μn {x | g x ≤ -t} := by
      rw [h_eq]
    rw [h1, h2]
    exact h_sum
  have h_half : μn {x | g x ≥ t} ≤ (1 / 2 : ENNReal) * μn {x | |g x| ≥ t} := by
    have h2ne : (2 : ENNReal) ≠ 0 := by norm_num
    have h2top : (2 : ENNReal) ≠ ⊤ := by norm_num
    rw [one_div]
    calc μn {x | g x ≥ t}
        = 2⁻¹ * (2 * μn {x | g x ≥ t}) := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel h2ne h2top, one_mul]
      _ ≤ 2⁻¹ * μn {x | |g x| ≥ t} := by gcongr
  exact h_half

/-- A measurable odd function has median zero under the standard Gaussian product measure:
`μ{g ≥ 0} ≥ 1/2` and `μ{g ≤ 0} ≥ 1/2`. -/
lemma gaussian_pi_median_zero {n : ℕ}
    (g : (Fin n → ℝ) → ℝ) (hg_meas : Measurable g) (hg_odd : ∀ x, g (-x) = -g x) :
    (1 / 2 : ENNReal) ≤
        (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1))
          {x | g x ≥ 0} ∧
      (1 / 2 : ENNReal) ≤
        (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1))
          {x | g x ≤ 0} := by
  let μn := MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
  have h_eq0 : {x : Fin n → ℝ | g x ≤ -0} = {x | g x ≤ 0} := by simp
  have h_eq :
      μn {x | g x ≥ 0} = μn {x | g x ≤ 0} := by
    have := gaussian_pi_measure_ge_eq_measure_le_neg g 0 hg_meas hg_odd
    simp only [neg_zero] at this
    exact this
  have h_union : {x | g x ≥ 0} ∪ {x | g x ≤ 0} = (Set.univ : Set (Fin n → ℝ)) := by
    ext x
    by_cases hx : g x ≥ 0
    · simp [hx]
    · have : g x ≤ 0 := by linarith
      simp [hx, this]
  have hμ_union : μn ({x | g x ≥ 0} ∪ {x | g x ≤ 0}) = 1 := by
    have : MeasureTheory.IsProbabilityMeasure μn :=
      MeasureTheory.Measure.pi.instIsProbabilityMeasure _
    simp [h_union, MeasureTheory.measure_univ]
  have h_le : μn ({x | g x ≥ 0} ∪ {x | g x ≤ 0}) ≤
      μn {x | g x ≥ 0} + μn {x | g x ≤ 0} :=
    MeasureTheory.measure_union_le _ _
  have h_union_le : 1 ≤ μn {x | g x ≥ 0} + μn {x | g x ≤ 0} := by
    rw [← hμ_union]; exact h_le
  -- Since μn {x | g x ≥ 0} = μn {x | g x ≤ 0}, we have 2 * μn {x | g x ≥ 0} ≥ 1
  have h_two : 1 ≤ 2 * μn {x | g x ≥ 0} := by
    calc 1 ≤ μn {x | g x ≥ 0} + μn {x | g x ≤ 0} := h_union_le
      _ = μn {x | g x ≥ 0} + μn {x | g x ≥ 0} := by rw [← h_eq]
      _ = 2 * μn {x | g x ≥ 0} := by rw [← two_mul]
  have h_half : (1 / 2 : ENNReal) ≤ μn {x | g x ≥ 0} := by
    have h2ne : (2 : ENNReal) ≠ 0 := by norm_num
    have h2top : (2 : ENNReal) ≠ ⊤ := by norm_num
    rw [one_div]
    calc (2 : ENNReal)⁻¹
        = 2⁻¹ * 1 := by rw [mul_one]
      _ ≤ 2⁻¹ * (2 * μn {x | g x ≥ 0}) := by gcongr
      _ = μn {x | g x ≥ 0} := by rw [← mul_assoc, ENNReal.inv_mul_cancel h2ne h2top, one_mul]
  have h_half' : (1 / 2 : ENNReal) ≤ μn {x | g x ≤ 0} := by
    rw [← h_eq]; exact h_half
  exact ⟨h_half, h_half'⟩

/-- If `v` is `L`-Lipschitz, then `z₂ ↦ v(z₁+z₂) - v(z₁-z₂)` is `2L`-Lipschitz. -/
lemma lipschitz_shift_diff {n : ℕ} (v : (Fin n → ℝ) → ℝ) (L : ℝ) (hL : 0 < L)
    (hv_lip : LipschitzWith ⟨L, hL.le⟩ v) (z1 : Fin n → ℝ) :
    LipschitzWith ⟨2 * L, by nlinarith [hL]⟩
      (fun z2 => v (z1 + z2) - v (z1 - z2)) := by
  refine LipschitzWith.of_dist_le_mul ?_
  intro z2 z2'
  have h1 :
      dist (v (z1 + z2)) (v (z1 + z2')) ≤ L * dist z2 z2' := by
    have := hv_lip.dist_le_mul (z1 + z2) (z1 + z2')
    have hcoef : ((⟨L, hL.le⟩ : NNReal) : ℝ) = L := NNReal.coe_mk L hL.le
    rw [← hcoef]
    rwa [dist_add_left] at this
  have h2 :
      dist (v (z1 - z2)) (v (z1 - z2')) ≤ L * dist z2 z2' := by
    have := hv_lip.dist_le_mul (z1 - z2) (z1 - z2')
    have hdist : dist (z1 - z2) (z1 - z2') = dist z2 z2' := by
      rw [dist_eq_norm, dist_eq_norm]
      simp only [sub_sub_sub_cancel_left]
      rw [norm_sub_rev]
    have hcoef : ((⟨L, hL.le⟩ : NNReal) : ℝ) = L := NNReal.coe_mk L hL.le
    rw [← hcoef]
    rwa [hdist] at this
  -- Triangle inequality in `ℝ`
  have htri : dist (v (z1 + z2) - v (z1 - z2)) (v (z1 + z2') - v (z1 - z2'))
      ≤ dist (v (z1 + z2)) (v (z1 + z2')) + dist (v (z1 - z2)) (v (z1 - z2')) := by
    simpa [sub_eq_add_neg] using
      (dist_add_add_le (v (z1 + z2)) (-v (z1 - z2)) (v (z1 + z2')) (-v (z1 - z2')))
  have hsum : dist (v (z1 + z2) - v (z1 - z2)) (v (z1 + z2') - v (z1 - z2'))
      ≤ (2 * L) * dist z2 z2' := by
    calc
      dist (v (z1 + z2) - v (z1 - z2)) (v (z1 + z2') - v (z1 - z2'))
          ≤ dist (v (z1 + z2)) (v (z1 + z2')) +
              dist (v (z1 - z2)) (v (z1 - z2')) := htri
      _ ≤ L * dist z2 z2' + L * dist z2 z2' := by
            exact add_le_add h1 h2
      _ = (2 * L) * dist z2 z2' := by ring
  change dist (v (z1 + z2) - v (z1 - z2)) (v (z1 + z2') - v (z1 - z2')) ≤
    (2 * L) * dist z2 z2'
  exact hsum

/-- The shift difference `z₂ ↦ v(z₁+z₂) - v(z₁-z₂)` is odd. -/
lemma shift_diff_odd {n : ℕ} (v : (Fin n → ℝ) → ℝ) (z1 z2 : Fin n → ℝ) :
    v (z1 + (-z2)) - v (z1 - (-z2)) = - (v (z1 + z2) - v (z1 - z2)) := by
  simp [sub_eq_add_neg, add_comm]

end Gaussian
