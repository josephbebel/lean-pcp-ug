import Gaussian.OU.Basic
import Gaussian.NoiseStability.ExpectationSwap
import Gaussian.RobustBorell.TimeReversal.NormNoiseSens.Basics
import Gaussian.RobustBorell.TimeReversal.NormNoiseSens.Plackett
import Gaussian.RobustBorell.TimeReversal.NormNoiseSens.PaperHalfspace
import Gaussian.Bivariate.Coupling.TwoCoeff
import Gaussian.Isoperimetry.Euclidean.LinearFunctional

/-!
# Time reversal: OU inner products for halfspaces

The diagonal inner-product identity used in the norm/noise-sensitivity lemma of Mossel–Neeman:

`E[ (P_t 1_B)(X) (P_u 1_B)(X) ] = rectProbExpNeg(u₀,u₀,t+u)`

for a halfspace `B = {x | ⟪a,x⟫ ≥ b}` with `u₀ = b / ‖a‖₂`.

The proof reduces to the 1D linear functional and then uses the two-coefficient coupling lemma
`Gaussian.BivariateGaussian.bivariateGaussian_map_twoCoeffCoupling`.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory ProbabilityTheory

noncomputable section

namespace TimeReversal

/-! ## 1D indicator helpers -/

/-- The indicator of the half-line `[c, ∞)` as a real-valued function. -/
def indIci (c : ℝ) (x : ℝ) : ℝ := if c ≤ x then 1 else 0

/-- The indicator of the quadrant `[c, ∞) × [c, ∞)` as a real-valued function on `ℝ × ℝ`. -/
def indIci₂ (c : ℝ) (p : ℝ × ℝ) : ℝ := if c ≤ p.1 ∧ c ≤ p.2 then 1 else 0

lemma indIci_measurable (c : ℝ) : Measurable (indIci c) := by
  unfold indIci
  refine Measurable.ite ?_ measurable_const measurable_const
  simpa [Set.Ici] using (measurableSet_Ici : MeasurableSet (Set.Ici c))

lemma indIci₂_measurable (c : ℝ) : Measurable (indIci₂ c) := by
  unfold indIci₂
  have hset : MeasurableSet {p : ℝ × ℝ | c ≤ p.1 ∧ c ≤ p.2} := by
    have h1 : MeasurableSet {p : ℝ × ℝ | c ≤ p.1} :=
      measurableSet_le measurable_const measurable_fst
    have h2 : MeasurableSet {p : ℝ × ℝ | c ≤ p.2} :=
      measurableSet_le measurable_const measurable_snd
    simpa [Set.ofPred_and] using h1.inter h2
  exact Measurable.ite (by simpa [indIci₂] using hset) measurable_const measurable_const

/-! ## Normalization of a halfspace normal -/

lemma sum_sq_div_sqrt_eq_one {n : ℕ} (a : Fin n → ℝ) (hσ_pos : 0 < ∑ i : Fin n, (a i) ^ 2) :
    let σ : ℝ := Real.sqrt (∑ i : Fin n, (a i) ^ 2)
    (∑ i : Fin n, (a i / σ) ^ 2) = 1 := by
  intro σ
  have hσ : 0 < σ := Real.sqrt_pos.2 hσ_pos
  have hσ_ne : σ ≠ 0 := ne_of_gt hσ
  have hσsq : σ ^ 2 = ∑ i : Fin n, (a i) ^ 2 := by
    simp [σ, Real.sq_sqrt hσ_pos.le]
  have hinv : (σ⁻¹ : ℝ) ^ 2 = (σ ^ 2)⁻¹ := by
    simp only [inv_pow]
  calc
    ∑ i : Fin n, (a i / σ) ^ 2
        = ∑ i : Fin n, (a i) ^ 2 * (σ ^ 2)⁻¹ := by
            refine Finset.sum_congr rfl ?_
            intro i _
            simp only [div_eq_mul_inv, pow_two, mul_left_comm, mul_comm, mul_inv_rev, mul_assoc]
    _ = (∑ i : Fin n, (a i) ^ 2) * (σ ^ 2)⁻¹ := by
            simpa using
              (Finset.sum_mul (s := Finset.univ) (f := fun i : Fin n => (a i) ^ 2)
                (a := (σ ^ 2)⁻¹)).symm
    _ = (σ ^ 2) * (σ ^ 2)⁻¹ := by
            simp only [hσsq]
    _ = 1 := by
            simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, pow_eq_zero_iff, hσ_ne,
              mul_inv_cancel₀]

/-! ## Halfspace membership depends only on the linear functional -/

lemma halfspace_mem_iff_linearFunctional_ge
    {n : ℕ} (a : Fin n → ℝ) (b : ℝ) (hσ_pos : 0 < ∑ i : Fin n, (a i) ^ 2) :
    let σ : ℝ := Real.sqrt (∑ i : Fin n, (a i) ^ 2)
    let v : Fin n → ℝ := fun i => a i / σ
    let L : (Fin n → ℝ) →ₗ[ℝ] ℝ := Gaussian.linearFunctional v
    ∀ x : Fin n → ℝ, (∑ i : Fin n, a i * x i ≥ b) ↔ (L x ≥ b / σ) := by
  intro σ v L x
  have hσ : 0 < σ := Real.sqrt_pos.2 hσ_pos
  have hσ_ne : σ ≠ 0 := ne_of_gt hσ
  have hL :
      L x = (∑ i : Fin n, a i * x i) * σ⁻¹ := by
    -- `L x = ∑ (a i / σ) * x i = (∑ a i * x i) * σ⁻¹`
    simp [L, Gaussian.linearFunctional, v, div_eq_mul_inv, Finset.sum_mul, mul_assoc, mul_left_comm, mul_comm]
  constructor
  · intro hx
    have : (∑ i : Fin n, a i * x i) * σ⁻¹ ≥ b * σ⁻¹ :=
      mul_le_mul_of_nonneg_right hx (by positivity : 0 ≤ (σ⁻¹ : ℝ))
    simpa [hL, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using this
  · intro hx
    have := mul_le_mul_of_nonneg_right hx (le_of_lt hσ)
    have hsimp1 : (b / σ) * σ = b := by field_simp [hσ_ne]
    have hsimp2 : (L x) * σ = ∑ i : Fin n, a i * x i := by
      simp only [hL, ne_eq, hσ_ne, not_false_eq_true, inv_mul_cancel_right₀]
    simpa [hsimp1, hsimp2, mul_assoc, mul_left_comm, mul_comm] using this

lemma linearFunctional_apply_affine {n : ℕ} (v : Fin n → ℝ) (ρ s : ℝ) (x z : Fin n → ℝ) :
    Gaussian.linearFunctional v (fun i => ρ * x i + s * z i) =
      ρ * Gaussian.linearFunctional v x + s * Gaussian.linearFunctional v z := by
  simp only [linearFunctional, LinearMap.coe_mk, AddHom.coe_mk, mul_add, mul_left_comm,
    Finset.sum_add_distrib, Finset.mul_sum]

/-! ## Main diagonal identity -/

/-- For the halfspace `B = {x | ⟪a, x⟫ ≥ b}` with `a ≠ 0` and `t, u ≥ 0`,
`E[(P_t 1_B)(X) (P_u 1_B)(X)] = rectProbExpNeg (b/‖a‖₂) (b/‖a‖₂) (t + u)`, the probability that
both coordinates of a bivariate Gaussian with correlation `exp(-(t+u))` are at least
`b/‖a‖₂`. -/
theorem gaussianMean_ornsteinUhlenbeck'_halfspace_mul_ornsteinUhlenbeck'_halfspace_eq_rectProbExpNeg
    {n : ℕ} (a : Fin n → ℝ) (b : ℝ) (t u : ℝ)
    (hσ_pos : 0 < ∑ i : Fin n, (a i) ^ 2) (ht : 0 ≤ t) (hu : 0 ≤ u) :
    gaussianMean n (fun x : (Fin n → ℝ) =>
        ornsteinUhlenbeck' n t (gaussianIndicator (n := n) {x | ∑ i : Fin n, a i * x i ≥ b}) x *
          ornsteinUhlenbeck' n u (gaussianIndicator (n := n) {x | ∑ i : Fin n, a i * x i ≥ b}) x) =
      NormNoiseSensPaper.rectProbExpNeg
        (u := b / Real.sqrt (∑ i : Fin n, (a i) ^ 2))
        (v := b / Real.sqrt (∑ i : Fin n, (a i) ^ 2)) (t + u) := by
  classical
  /-
  We first reduce the entire computation to 1D using the linear functional `L(x) = ⟪v,x⟫`
  associated to the halfspace, and then apply the 1D `twoCoeffCoupling` lemma. This avoids a
  vector-valued coupling on `Fin n`.
  -/

  set σ : ℝ := Real.sqrt (∑ i : Fin n, (a i) ^ 2)
  have hσ : 0 < σ := Real.sqrt_pos.2 hσ_pos
  have hσ_ne : σ ≠ 0 := ne_of_gt hσ
  set c : ℝ := b / σ
  let v : Fin n → ℝ := fun i => a i / σ
  have hv : (∑ i : Fin n, (v i) ^ 2) = 1 := by
    simpa [v, σ] using (sum_sq_div_sqrt_eq_one (a := a) hσ_pos)
  let L : (Fin n → ℝ) →ₗ[ℝ] ℝ := Gaussian.linearFunctional v

  let B : Set (Fin n → ℝ) := {x | ∑ i : Fin n, a i * x i ≥ b}
  let indB : (Fin n → ℝ) → ℝ := gaussianIndicator (n := n) B

  have hmem : ∀ x : Fin n → ℝ, x ∈ B ↔ L x ≥ c := by
    intro x
    have := halfspace_mem_iff_linearFunctional_ge (a := a) (b := b) hσ_pos x
    simpa [B, c, σ, v, L] using this
  have hindB : ∀ x : Fin n → ℝ, indB x = if c ≤ L x then 1 else 0 := by
    intro x
    by_cases hx : x ∈ B
    · have : c ≤ L x := (hmem x).1 hx
      simp [indB, gaussianIndicator, setIndicator', hx, this, c]
    · have : ¬ c ≤ L x := by
        intro hle
        exact hx ((hmem x).2 hle)
      simp [indB, gaussianIndicator, setIndicator', hx, this, c]

  -- `L(X) ~ N(0, 1)`.
  have hmapL : Measure.map L (gaussianPi n) = ProbabilityTheory.gaussianReal 0 1 := by
    change Measure.map (Gaussian.linearFunctional v) (gaussianPi n) = ProbabilityTheory.gaussianReal 0 1
    exact Gaussian.gaussianPi_map_linearFunctional (v := v) hv

  set ρ₁ : ℝ := Real.exp (-t)
  set ρ₂ : ℝ := Real.exp (-u)
  set s₁ : ℝ := Real.sqrt (1 - ρ₁ ^ 2)
  set s₂ : ℝ := Real.sqrt (1 - ρ₂ ^ 2)

  -- 1D OU smoothing of an upper halfline at threshold `c`.
  let OU1D (τ : ℝ) (x : ℝ) : ℝ :=
    ∫ z : ℝ, indIci c (Real.exp (-τ) * x + Real.sqrt (1 - Real.exp (-τ) ^ 2) * z)
      ∂(ProbabilityTheory.gaussianReal 0 1)

  -- Rewrite `ornsteinUhlenbeck'` for this halfspace as a function of `L x` only.
  have hOU :
      ∀ τ : ℝ,
        ornsteinUhlenbeck' n τ indB =
          fun x => OU1D τ (L x) := by
    intro τ
    funext x
    unfold ornsteinUhlenbeck' gaussianNoiseOp OU1D
    have hLmeas : Measurable L := Gaussian.linearFunctional_measurable v
    have h_aff :
        (fun z : Fin n → ℝ =>
            indIci c
              (Real.exp (-τ) * L x + Real.sqrt (1 - Real.exp (-τ) ^ 2) * L z)) =
          (fun z : Fin n → ℝ =>
            indIci c
              (Real.exp (-τ) * L x + Real.sqrt (1 - Real.exp (-τ) ^ 2) * L z)) := by
      rfl
    have hindB' :
        (fun z : Fin n → ℝ => indB (fun i => Real.exp (-τ) * x i + Real.sqrt (1 - Real.exp (-τ) ^ 2) * z i)) =
          fun z : Fin n → ℝ =>
            indIci c (L (fun i => Real.exp (-τ) * x i + Real.sqrt (1 - Real.exp (-τ) ^ 2) * z i)) := by
      funext z
      simp [hindB, indIci, L]
    -- `L` is linear, so it commutes with the affine map.
    have hlin :
        ∀ z : Fin n → ℝ,
          L (fun i => Real.exp (-τ) * x i + Real.sqrt (1 - Real.exp (-τ) ^ 2) * z i) =
            Real.exp (-τ) * L x + Real.sqrt (1 - Real.exp (-τ) ^ 2) * L z := by
      intro z
      simpa [L, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_comm, add_left_comm] using
        (linearFunctional_apply_affine (v := v) (ρ := Real.exp (-τ))
          (s := Real.sqrt (1 - Real.exp (-τ) ^ 2)) (x := x) (z := z))
    have hmapInt :
        (∫ z : Fin n → ℝ,
            indIci c (Real.exp (-τ) * L x + Real.sqrt (1 - Real.exp (-τ) ^ 2) * L z) ∂gaussianPi n) =
          ∫ z : ℝ, indIci c (Real.exp (-τ) * L x + Real.sqrt (1 - Real.exp (-τ) ^ 2) * z)
            ∂(ProbabilityTheory.gaussianReal 0 1) := by
      have hmeas :
          Measurable fun z : ℝ =>
            indIci c (Real.exp (-τ) * L x + Real.sqrt (1 - Real.exp (-τ) ^ 2) * z) := by
        have : Measurable fun z : ℝ => Real.exp (-τ) * L x + Real.sqrt (1 - Real.exp (-τ) ^ 2) * z := by
          fun_prop
        exact (indIci_measurable (c := c)).comp this
      let f1 : ℝ → ℝ :=
        fun z => indIci c (Real.exp (-τ) * L x + Real.sqrt (1 - Real.exp (-τ) ^ 2) * z)
      have hf1 : AEStronglyMeasurable f1 (Measure.map L (gaussianPi n)) := (hmeas).aestronglyMeasurable
      have :=
        (MeasureTheory.integral_map (μ := gaussianPi n) (φ := L) (f := f1)
          hLmeas.aemeasurable hf1).symm
      simpa [f1, hmapL] using this
    simpa [hindB', hlin] using hmapInt

  have hOUt : ornsteinUhlenbeck' n t indB = fun x => OU1D t (L x) := hOU t
  have hOUu : ornsteinUhlenbeck' n u indB = fun x => OU1D u (L x) := hOU u

  -- Reduce the whole expectation to 1D by pushing forward under `L`.
  have hreduce :
      gaussianMean n (fun x => ornsteinUhlenbeck' n t indB x * ornsteinUhlenbeck' n u indB x) =
        ∫ x : ℝ, OU1D t x * OU1D u x ∂(ProbabilityTheory.gaussianReal 0 1) := by
    unfold gaussianMean
    have hLmeas : Measurable L := Gaussian.linearFunctional_measurable v
    let f1 : ℝ → ℝ := fun x : ℝ => OU1D t x * OU1D u x
    have hOU1D_meas : ∀ τ : ℝ, Measurable (OU1D τ) := by
      intro τ
      let Fτ : ℝ → ℝ → ℝ :=
        fun x z =>
          indIci c (Real.exp (-τ) * x + Real.sqrt (1 - Real.exp (-τ) ^ 2) * z)
      have hFτ_meas : Measurable (Function.uncurry Fτ) := by
        have ha : Measurable fun p : ℝ × ℝ =>
            Real.exp (-τ) * p.1 + Real.sqrt (1 - Real.exp (-τ) ^ 2) * p.2 := by
          fun_prop
        have : Measurable fun p : ℝ × ℝ =>
            indIci c (Real.exp (-τ) * p.1 + Real.sqrt (1 - Real.exp (-τ) ^ 2) * p.2) :=
          (indIci_measurable (c := c)).comp ha
        change Measurable (fun p : ℝ × ℝ =>
          indIci c (Real.exp (-τ) * p.1 + Real.sqrt (1 - Real.exp (-τ) ^ 2) * p.2))
        exact this
      have hFτ_sm : StronglyMeasurable (Function.uncurry Fτ) := hFτ_meas.stronglyMeasurable
      have hsm :
          StronglyMeasurable (fun x : ℝ => ∫ z : ℝ, Fτ x z ∂(ProbabilityTheory.gaussianReal 0 1)) :=
        (MeasureTheory.StronglyMeasurable.integral_prod_right
          (ν := ProbabilityTheory.gaussianReal 0 1) hFτ_sm)
      simpa [OU1D, Fτ] using hsm.measurable
    have hf1_meas : Measurable f1 := (hOU1D_meas t).mul (hOU1D_meas u)
    have hf1 : AEStronglyMeasurable f1 (Measure.map L (gaussianPi n)) := hf1_meas.aestronglyMeasurable
    have :=
      (MeasureTheory.integral_map (μ := gaussianPi n) (φ := L) (f := f1)
        hLmeas.aemeasurable hf1).symm
    have hfun :
        (fun x : Fin n → ℝ =>
            ornsteinUhlenbeck' n t indB x * ornsteinUhlenbeck' n u indB x) =
          fun x : Fin n → ℝ => (OU1D t (L x)) * (OU1D u (L x)) := by
      funext x
      simp [hOUt, hOUu]
    simpa [f1, hmapL, hfun] using this

  -- Evaluate the 1D integral by the 1D two-coefficient coupling.
  let μ : Measure ℝ := ProbabilityTheory.gaussianReal 0 1
  let μ3 : Measure (ℝ × (ℝ × ℝ)) := μ.prod (μ.prod μ)
  have hρ₁' : ρ₁ ^ 2 ≤ 1 := by
    have hle : ρ₁ ≤ 1 := by
      have : (-t) ≤ 0 := by linarith
      simpa [ρ₁] using (Real.exp_le_one_iff.2 this)
    have h0 : 0 ≤ ρ₁ := (Real.exp_pos _).le
    nlinarith
  have hρ₂' : ρ₂ ^ 2 ≤ 1 := by
    have hle : ρ₂ ≤ 1 := by
      have : (-u) ≤ 0 := by linarith
      simpa [ρ₂] using (Real.exp_le_one_iff.2 this)
    have h0 : 0 ≤ ρ₂ := (Real.exp_pos _).le
    nlinarith

  let Φ : ℝ × (ℝ × ℝ) → ℝ :=
    fun p =>
      indIci c (ρ₁ * p.1 + s₁ * p.2.1) * indIci c (ρ₂ * p.1 + s₂ * p.2.2)

  have h1D :
      (∫ x : ℝ, OU1D t x * OU1D u x ∂μ) =
        ∫ p : ℝ × (ℝ × ℝ), Φ p ∂μ3 := by
    have hpoint :
        ∀ x : ℝ,
          (∫ z₁ : ℝ, indIci c (ρ₁ * x + s₁ * z₁) ∂μ) *
              (∫ z₂ : ℝ, indIci c (ρ₂ * x + s₂ * z₂) ∂μ) =
            ∫ z : ℝ × ℝ,
              indIci c (ρ₁ * x + s₁ * z.1) * indIci c (ρ₂ * x + s₂ * z.2) ∂(μ.prod μ) := by
      intro x
      simpa using
        (MeasureTheory.integral_prod_mul (μ := μ) (ν := μ)
          (f := fun z₁ : ℝ => indIci c (ρ₁ * x + s₁ * z₁))
          (g := fun z₂ : ℝ => indIci c (ρ₂ * x + s₂ * z₂))).symm
    have hOUt1 : ∀ x : ℝ, OU1D t x = ∫ z : ℝ, indIci c (ρ₁ * x + s₁ * z) ∂μ := by
      intro x
      simp [OU1D, μ, ρ₁, s₁]
    have hOUu1 : ∀ x : ℝ, OU1D u x = ∫ z : ℝ, indIci c (ρ₂ * x + s₂ * z) ∂μ := by
      intro x
      simp [OU1D, μ, ρ₂, s₂]
    have h1 :
        (∫ x : ℝ, OU1D t x * OU1D u x ∂μ) =
          ∫ x : ℝ,
            (∫ z : ℝ × ℝ, indIci c (ρ₁ * x + s₁ * z.1) * indIci c (ρ₂ * x + s₂ * z.2) ∂(μ.prod μ))
            ∂μ := by
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards with x
      simp [hOUt1 x, hOUu1 x, hpoint x]
    -- Reassociate into an integral of `Φ (x, (z₁, z₂))` over `μ3 = μ.prod (μ.prod μ)`.
    have hΦ_meas : Measurable Φ := by
      have h1 : Measurable fun p : ℝ × (ℝ × ℝ) => ρ₁ * p.1 + s₁ * p.2.1 := by fun_prop
      have h2 : Measurable fun p : ℝ × (ℝ × ℝ) => ρ₂ * p.1 + s₂ * p.2.2 := by fun_prop
      exact (indIci_measurable (c := c)).comp h1 |>.mul ((indIci_measurable (c := c)).comp h2)
    have hΦ_int : MeasureTheory.Integrable Φ μ3 := by
      refine MeasureTheory.Integrable.of_bound hΦ_meas.aestronglyMeasurable (C := (1 : ℝ)) ?_
      filter_upwards with p
      have hle1 : |indIci c (ρ₁ * p.1 + s₁ * p.2.1)| ≤ (1 : ℝ) := by
        by_cases h : c ≤ ρ₁ * p.1 + s₁ * p.2.1 <;> simp [indIci, h]
      have hle2 : |indIci c (ρ₂ * p.1 + s₂ * p.2.2)| ≤ (1 : ℝ) := by
        by_cases h : c ≤ ρ₂ * p.1 + s₂ * p.2.2 <;> simp [indIci, h]
      calc
        ‖Φ p‖ = |Φ p| := by simp [Real.norm_eq_abs]
        _ = |indIci c (ρ₁ * p.1 + s₁ * p.2.1) * indIci c (ρ₂ * p.1 + s₂ * p.2.2)| := by
              simp [Φ]
        _ ≤ |indIci c (ρ₁ * p.1 + s₁ * p.2.1)| * |indIci c (ρ₂ * p.1 + s₂ * p.2.2)| := by
              simp [abs_mul]
        _ ≤ 1 * 1 := by gcongr
        _ = (1 : ℝ) := by ring
    have hprod :
        (∫ p : ℝ × (ℝ × ℝ), Φ p ∂μ3) =
          ∫ x : ℝ, (∫ z : ℝ × ℝ, Φ (x, z) ∂(μ.prod μ)) ∂μ := by
      simpa [μ3] using (MeasureTheory.integral_prod (μ := μ) (ν := (μ.prod μ)) (f := Φ) hΦ_int)
    have h1' :
        (∫ x : ℝ,
            (∫ z : ℝ × ℝ,
                indIci c (ρ₁ * x + s₁ * z.1) * indIci c (ρ₂ * x + s₂ * z.2) ∂μ.prod μ) ∂μ) =
          ∫ x : ℝ, (∫ z : ℝ × ℝ, Φ (x, z) ∂(μ.prod μ)) ∂μ := by
      rfl
    calc
      (∫ x : ℝ, OU1D t x * OU1D u x ∂μ)
          = ∫ x : ℝ,
              (∫ z : ℝ × ℝ,
                  indIci c (ρ₁ * x + s₁ * z.1) * indIci c (ρ₂ * x + s₂ * z.2) ∂μ.prod μ) ∂μ := h1
      _ = ∫ x : ℝ, (∫ z : ℝ × ℝ, Φ (x, z) ∂μ.prod μ) ∂μ := h1'
      _ = ∫ p : ℝ × (ℝ × ℝ), Φ p ∂μ3 := hprod.symm

  -- Push forward `μ3` by the 1D two-coefficient coupling.
  let cpl : ℝ × (ℝ × ℝ) → ℝ × ℝ := BivariateGaussian.twoCoeffCoupling ρ₁ ρ₂
  have hcpl : Measurable cpl := BivariateGaussian.measurable_twoCoeffCoupling ρ₁ ρ₂
  have hmap_cpl : μ3.map cpl = bivariateGaussian (ρ₁ * ρ₂) := by
    simpa [μ3, μ] using
      (BivariateGaussian.bivariateGaussian_map_twoCoeffCoupling (α := ρ₁) (β := ρ₂) hρ₁' hρ₂')

  have hΦ_cpl : ∀ p : ℝ × (ℝ × ℝ), Φ p = indIci₂ c (cpl p) := by
    intro p
    set x := p.1
    set z₁ := p.2.1
    set z₂ := p.2.2
    by_cases h1 : c ≤ ρ₁ * x + s₁ * z₁ <;> by_cases h2 : c ≤ ρ₂ * x + s₂ * z₂ <;>
      simp [Φ, indIci₂, indIci, cpl, BivariateGaussian.twoCoeffCoupling, x, z₁, z₂, s₁, s₂, h1, h2]

  have hIntegralIci :
      (∫ p : ℝ × (ℝ × ℝ), Φ p ∂μ3) =
        (bivariateGaussian (ρ₁ * ρ₂)).real (Set.Ici (c, c)) := by
    have hIci_meas : MeasurableSet (Set.Ici (c, c) : Set (ℝ × ℝ)) := measurableSet_Ici
    -- change of variables by `cpl`
    have hmeas_ind : Measurable (fun q : ℝ × ℝ => indIci₂ c q) := indIci₂_measurable (c := c)
    have hmapInt :
        (∫ p : ℝ × (ℝ × ℝ), indIci₂ c (cpl p) ∂μ3) =
          ∫ q : ℝ × ℝ, indIci₂ c q ∂(μ3.map cpl) := by
      simpa using
        (MeasureTheory.integral_map (μ := μ3) hcpl.aemeasurable hmeas_ind.aestronglyMeasurable).symm
    have hind_eq :
        (fun q : ℝ × ℝ => indIci₂ c q) =
          (Set.Ici (c, c) : Set (ℝ × ℝ)).indicator (fun _ => (1 : ℝ)) := by
      funext q
      by_cases hq : q ∈ (Set.Ici (c, c) : Set (ℝ × ℝ))
      · have : c ≤ q.1 ∧ c ≤ q.2 := Prod.mk_le_mk.mp (by simpa [Set.mem_Ici] using hq)
        simp [indIci₂, this, Set.indicator_of_mem, hq]
      · have : ¬ (c ≤ q.1 ∧ c ≤ q.2) := by
          intro h
          exact hq (by simpa [Set.mem_Ici] using (Prod.mk_le_mk.mpr h))
        simp [indIci₂, this, Set.indicator_of_notMem, hq]
    have hreal :
        (∫ q : ℝ × ℝ, indIci₂ c q ∂(bivariateGaussian (ρ₁ * ρ₂))) =
          (bivariateGaussian (ρ₁ * ρ₂)).real (Set.Ici (c, c)) := by
      simp [hind_eq]
    calc
      (∫ p : ℝ × (ℝ × ℝ), Φ p ∂μ3)
          = ∫ p : ℝ × (ℝ × ℝ), indIci₂ c (cpl p) ∂μ3 := by
              refine MeasureTheory.integral_congr_ae ?_
              filter_upwards with p
              simp [hΦ_cpl]
      _ = ∫ q : ℝ × ℝ, indIci₂ c q ∂(μ3.map cpl) := hmapInt
      _ = ∫ q : ℝ × ℝ, indIci₂ c q ∂(bivariateGaussian (ρ₁ * ρ₂)) := by simp [hmap_cpl]
      _ = (bivariateGaussian (ρ₁ * ρ₂)).real (Set.Ici (c, c)) := hreal

  have hρmul : ρ₁ * ρ₂ = Real.exp (-(t + u)) := by
    have h : (-t) + (-u) = -(t + u) := by ring
    calc
      ρ₁ * ρ₂ = Real.exp (-t) * Real.exp (-u) := by simp [ρ₁, ρ₂]
      _ = Real.exp ((-t) + (-u)) := by simp [Real.exp_add]
      _ = Real.exp (-(t + u)) := by simp [h]

  calc
    gaussianMean n (fun x : Fin n → ℝ => ornsteinUhlenbeck' n t indB x * ornsteinUhlenbeck' n u indB x)
        = ∫ x : ℝ, OU1D t x * OU1D u x ∂μ := hreduce
    _ = ∫ p : ℝ × (ℝ × ℝ), Φ p ∂μ3 := h1D
    _ = (bivariateGaussian (ρ₁ * ρ₂)).real (Set.Ici (c, c)) := hIntegralIci
    _ = NormNoiseSensPaper.rectProbExpNeg
          (u := b / Real.sqrt (∑ i : Fin n, (a i) ^ 2))
          (v := b / Real.sqrt (∑ i : Fin n, (a i) ^ 2)) (t + u) := by
          simp [NormNoiseSensPaper.rectProbExpNeg, c, σ, hρmul]

end TimeReversal

end

end Gaussian.RobustBorell
