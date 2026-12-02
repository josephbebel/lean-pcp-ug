import Mathlib.MeasureTheory.Function.L2Space
import Gaussian.NoiseOp.Basic
import Gaussian.NoiseOp.StronglyMeasurable
import Gaussian.NoiseOp.MeasurePreserving
import Gaussian.Hermite.Multi.L2
import Gaussian.Measure.CauchySchwarz

/-!
# `L²` contraction for the Gaussian noise operator

For bounded measurable `f` and `ρ² ≤ 1`, `‖U_ρ f‖₂ ≤ ‖f‖₂` in `L²(γⁿ)`. It is proved in integral
form (`integral_sq_gaussianNoiseOp_le`), by Cauchy–Schwarz on the inner noise integral and the fact
that `(x, z) ↦ ρx + √(1-ρ²)z` pushes `γⁿ × γⁿ` forward to `γⁿ`, and then restated with square
roots (`gaussianNoiseOp_contraction_L2`) and with `Lp` norms (`gaussianNoiseOp_contraction_L2_Lp`).
-/

namespace Gaussian

open scoped BigOperators ENNReal InnerProductSpace
open Real _root_.MeasureTheory ProbabilityTheory

noncomputable section

section

variable {n : ℕ}

local notation3 "μg" => (gaussianPi n)

/-- If `|f| ≤ M` everywhere, then `|U_ρ f| ≤ M` everywhere. -/
lemma abs_gaussianNoiseOp_le_of_abs_le {ρ : ℝ} {f : (Fin n → ℝ) → ℝ} {M : ℝ}
    (hM : ∀ x, |f x| ≤ M) :
    ∀ x, |gaussianNoiseOp n ρ f x| ≤ M := by
  intro x
  unfold gaussianNoiseOp
  have habs :
      |∫ z : Fin n → ℝ, f (fun i => ρ * x i + Real.sqrt (1 - ρ ^ 2) * z i) ∂μg|
        ≤ ∫ z : Fin n → ℝ, |f (fun i => ρ * x i + Real.sqrt (1 - ρ ^ 2) * z i)| ∂μg := by
    simpa using (MeasureTheory.abs_integral_le_integral_abs
      (f := fun z : Fin n → ℝ => f (fun i => ρ * x i + Real.sqrt (1 - ρ ^ 2) * z i))
      (μ := μg))
  have hle :
      (∫ z : Fin n → ℝ, |f (fun i => ρ * x i + Real.sqrt (1 - ρ ^ 2) * z i)| ∂μg) ≤ M := by
    have hmono :
        (∫ z : Fin n → ℝ, |f (fun i => ρ * x i + Real.sqrt (1 - ρ ^ 2) * z i)| ∂μg) ≤
          ∫ _z : Fin n → ℝ, M ∂μg := by
      refine MeasureTheory.integral_mono_of_nonneg ?_ (MeasureTheory.integrable_const M) ?_
      · exact Filter.Eventually.of_forall (fun _ => abs_nonneg _)
      · exact Filter.Eventually.of_forall (fun z => hM _)
    have : (∫ _z : Fin n → ℝ, M ∂μg) = M := by
      simp [MeasureTheory.integral_const]
    exact (hmono.trans_eq this)
  exact le_trans habs hle

/-- On a probability space, `(∫ h)² ≤ ∫ h²` for bounded measurable `h`. -/
lemma _root_.Gaussian.NoiseOp.sq_integral_le_integral_sq_of_bdd {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {h : α → ℝ} (hh_meas : Measurable h)
    (hh_bdd : ∃ M : ℝ, ∀ x, |h x| ≤ M) :
    (∫ x, h x ∂μ) ^ (2 : ℕ) ≤ ∫ x, (h x) ^ (2 : ℕ) ∂μ := by
  exact Gaussian.sq_integral_le_integral_sq_of_bdd μ hh_meas hh_bdd

/-- `L²` contraction in integral form: for `ρ² ≤ 1` and bounded measurable `f`,
`∫ (U_ρ f)² dγⁿ ≤ ∫ f² dγⁿ`. -/
lemma integral_sq_gaussianNoiseOp_le (ρ : ℝ) (hρ_sq : ρ ^ 2 ≤ 1)
    (f : (Fin n → ℝ) → ℝ) (hf_meas : Measurable f) (hf_bdd : ∃ M : ℝ, ∀ x, |f x| ≤ M) :
    (∫ x, (gaussianNoiseOp n ρ f x) ^ (2 : ℕ) ∂μg) ≤ ∫ x, (f x) ^ (2 : ℕ) ∂μg := by
  classical
  obtain ⟨M, hM⟩ := hf_bdd
  -- Pointwise, `(U_ρ f(x))² ≤ ∫ f(ρx + √(1-ρ²)z)² dz` by Cauchy–Schwarz.
  have hpoint :
      ∀ x : Fin n → ℝ,
        (gaussianNoiseOp n ρ f x) ^ (2 : ℕ) ≤
          ∫ z : Fin n → ℝ, (f (fun i => ρ * x i + Real.sqrt (1 - ρ ^ 2) * z i)) ^ (2 : ℕ) ∂μg := by
    intro x
    have h_meas :
        Measurable (fun z : Fin n → ℝ =>
          f (fun i => ρ * x i + Real.sqrt (1 - ρ ^ 2) * z i)) := by
      apply hf_meas.comp
      refine Measurable.of_eval (fun i => ?_)
      exact (measurable_const.mul measurable_const).add
        (measurable_const.mul (measurable_pi_apply i))
    have h_bdd' : ∃ M : ℝ, ∀ z : Fin n → ℝ,
        |f (fun i => ρ * x i + Real.sqrt (1 - ρ ^ 2) * z i)| ≤ M := by
      refine ⟨M, ?_⟩
      intro z
      exact hM _
    have hcs :=
      Gaussian.NoiseOp.sq_integral_le_integral_sq_of_bdd (μ := μg) (h := fun z : Fin n → ℝ =>
        f (fun i => ρ * x i + Real.sqrt (1 - ρ ^ 2) * z i)) h_meas h_bdd'
    change
      ((∫ z : Fin n → ℝ,
          f (fun i => ρ * x i + Real.sqrt (1 - ρ ^ 2) * z i) ∂μg) ^ (2 : ℕ)) ≤
        ∫ z : Fin n → ℝ,
          (f (fun i => ρ * x i + Real.sqrt (1 - ρ ^ 2) * z i)) ^ (2 : ℕ) ∂μg
    simpa [pow_two] using hcs
  have h_int :
      Integrable
        (fun x : (Fin n → ℝ) × (Fin n → ℝ) =>
          (f (stdCouplingVec (n := n) ρ x)) ^ (2 : ℕ)) ((μg).prod μg) := by
    refine MeasureTheory.Integrable.of_bound ?_ (M ^ (2 : ℕ)) ?_
    · -- Measurability of `(f ∘ stdCouplingVec ρ)²`.
      have hT : Measurable (stdCouplingVec (n := n) ρ) :=
        measurable_stdCouplingVec (n := n) ρ
      have hf2 : Measurable (fun x : Fin n → ℝ => (f x) ^ (2 : ℕ)) := by
        exact hf_meas.pow_const 2
      exact (hf2.comp hT).aestronglyMeasurable
    · refine Filter.Eventually.of_forall (fun xz => ?_)
      have : |f (stdCouplingVec (n := n) ρ xz)| ≤ M := hM _
      have hnonneg : 0 ≤ M := le_trans (abs_nonneg _) this
      have h' : |f (stdCouplingVec (n := n) ρ xz)| ≤ M := this
      have h'' : |f (stdCouplingVec (n := n) ρ xz)| * |f (stdCouplingVec (n := n) ρ xz)| ≤ M * M :=
        mul_le_mul h' h' (abs_nonneg _) (le_trans (abs_nonneg _) h')
      simpa [pow_two, Real.norm_eq_abs] using h''

  have h_outer :
      (∫ x, (gaussianNoiseOp n ρ f x) ^ (2 : ℕ) ∂μg) ≤
        ∫ x : Fin n → ℝ,
          ∫ z : Fin n → ℝ, (f (fun i => ρ * x i + Real.sqrt (1 - ρ ^ 2) * z i)) ^ (2 : ℕ) ∂μg ∂μg := by
    refine MeasureTheory.integral_mono_of_nonneg ?_ ?_ ?_
    · exact Filter.Eventually.of_forall (fun _ => pow_two_nonneg _)
    · -- The right side is integrable in `x`, by Fubini.
      change Integrable
        (fun x : Fin n → ℝ =>
          ∫ y : Fin n → ℝ, (f (stdCouplingVec (n := n) ρ (x, y))) ^ (2 : ℕ) ∂μg) μg
      exact h_int.integral_prod_left
    · exact Filter.Eventually.of_forall hpoint

  -- Fubini, then the pushforward of `γⁿ × γⁿ` under the coupling map is `γⁿ`.
  have h_fubini :
      (∫ x : Fin n → ℝ,
          ∫ z : Fin n → ℝ, (f (fun i => ρ * x i + Real.sqrt (1 - ρ ^ 2) * z i)) ^ (2 : ℕ) ∂μg ∂μg)
        = ∫ xz : (Fin n → ℝ) × (Fin n → ℝ), (f (stdCouplingVec (n := n) ρ xz)) ^ (2 : ℕ) ∂((μg).prod μg) := by
    symm
    change
      (∫ xz : (Fin n → ℝ) × (Fin n → ℝ),
          (f (stdCouplingVec (n := n) ρ xz)) ^ (2 : ℕ) ∂((μg).prod μg)) =
        ∫ x : Fin n → ℝ,
          ∫ y : Fin n → ℝ, (f (stdCouplingVec (n := n) ρ (x, y))) ^ (2 : ℕ) ∂μg ∂μg
    exact MeasureTheory.integral_prod (fun xz =>
      (f (stdCouplingVec (n := n) ρ xz)) ^ (2 : ℕ)) h_int

  have h_push :
      (∫ xz : (Fin n → ℝ) × (Fin n → ℝ), (f (stdCouplingVec (n := n) ρ xz)) ^ (2 : ℕ) ∂((μg).prod μg))
        = ∫ y : Fin n → ℝ, (f y) ^ (2 : ℕ) ∂μg := by
    have hT : Measurable (stdCouplingVec (n := n) ρ) :=
      measurable_stdCouplingVec (n := n) ρ
    have hf2_sm :
        AEStronglyMeasurable (fun y : Fin n → ℝ => (f y) ^ (2 : ℕ))
          (((μg).prod μg).map (stdCouplingVec (n := n) ρ)) := by
      exact (hf_meas.pow_const 2).aestronglyMeasurable
    have hmap := gaussianPi_prod_map_stdCouplingVec (n := n) (ρ := ρ) hρ_sq
    calc
      (∫ xz, (f (stdCouplingVec (n := n) ρ xz)) ^ (2 : ℕ) ∂((μg).prod μg))
          = ∫ y, (f y) ^ (2 : ℕ) ∂(((μg).prod μg).map (stdCouplingVec (n := n) ρ)) := by
              symm
              exact (MeasureTheory.integral_map hT.aemeasurable hf2_sm)
      _ = ∫ y, (f y) ^ (2 : ℕ) ∂μg := by simp [hmap]

  calc
    (∫ x, (gaussianNoiseOp n ρ f x) ^ (2 : ℕ) ∂μg)
        ≤ ∫ x, ∫ z, (f (fun i => ρ * x i + Real.sqrt (1 - ρ ^ 2) * z i)) ^ (2 : ℕ) ∂μg ∂μg := h_outer
    _ = ∫ xz : (Fin n → ℝ) × (Fin n → ℝ), (f (stdCouplingVec (n := n) ρ xz)) ^ (2 : ℕ) ∂((μg).prod μg) := h_fubini
    _ = ∫ y : Fin n → ℝ, (f y) ^ (2 : ℕ) ∂μg := h_push

/-- `L²` contraction: for `ρ² ≤ 1` and bounded measurable `f`,
`√(∫ (U_ρ f)² dγⁿ) ≤ √(∫ f² dγⁿ)`. -/
theorem gaussianNoiseOp_contraction_L2
    (ρ : ℝ) (hρ_sq : ρ ^ 2 ≤ 1)
    (f : (Fin n → ℝ) → ℝ) (hf_meas : Measurable f) (hf_bdd : ∃ M : ℝ, ∀ x, |f x| ≤ M) :
    Real.sqrt (∫ x, (gaussianNoiseOp n ρ f x) ^ (2 : ℕ) ∂μg) ≤
      Real.sqrt (∫ x, (f x) ^ (2 : ℕ) ∂μg) := by
  exact Real.sqrt_le_sqrt (integral_sq_gaussianNoiseOp_le (n := n) (ρ := ρ) hρ_sq f hf_meas hf_bdd)

/-- `L²` contraction in `Lp` norm: for `ρ² ≤ 1` and bounded measurable `f`, the `L²(γⁿ)` norm of
`U_ρ f` is at most that of `f`. Both are bounded, hence in `L²`. -/
theorem gaussianNoiseOp_contraction_L2_Lp
    (ρ : ℝ) (hρ_sq : ρ ^ 2 ≤ 1)
    (f : (Fin n → ℝ) → ℝ) (hf_meas : Measurable f) (hf_bdd : ∃ M : ℝ, ∀ x, |f x| ≤ M) :
    let hf2 : MemLp f 2 μg :=
      MeasureTheory.MemLp.of_bound (μ := μg) (p := (2 : ℝ≥0∞)) hf_meas.aestronglyMeasurable
        (Classical.choose hf_bdd)
        (Filter.Eventually.of_forall (fun x => by
          simpa [Real.norm_eq_abs] using (Classical.choose_spec hf_bdd x)))
    ;
    let hUf2 : MemLp (gaussianNoiseOp n ρ f) 2 μg :=
      MeasureTheory.MemLp.of_bound (μ := μg) (p := (2 : ℝ≥0∞))
        (by
          exact (stronglyMeasurable_gaussianNoiseOp n ρ f hf_meas).aestronglyMeasurable)
        (Classical.choose hf_bdd)
        (Filter.Eventually.of_forall (fun x => by
          have h := abs_gaussianNoiseOp_le_of_abs_le (n := n) (ρ := ρ) (f := f)
            (M := Classical.choose hf_bdd) (Classical.choose_spec hf_bdd)
          simpa [Real.norm_eq_abs] using (h x)))
    ;
    ‖hUf2.toLp (gaussianNoiseOp n ρ f)‖ ≤ ‖hf2.toLp f‖ := by
  intro hf2 hUf2
  set u : (Fin n → ℝ) →₂[μg] ℝ := hUf2.toLp (gaussianNoiseOp n ρ f)
  set v : (Fin n → ℝ) →₂[μg] ℝ := hf2.toLp f

  have hu : (fun x => u x) =ᵐ[μg] gaussianNoiseOp n ρ f := by
    simpa [u] using (MeasureTheory.MemLp.coeFn_toLp hUf2)
  have hv : (fun x => v x) =ᵐ[μg] f := by
    simpa [v] using (MeasureTheory.MemLp.coeFn_toLp hf2)

  have hu_mul : (fun x => u x * u x) =ᵐ[μg] fun x => (gaussianNoiseOp n ρ f x) ^ (2 : ℕ) := by
    filter_upwards [hu] with x hx
    simp [hx, pow_two]
  have hv_mul : (fun x => v x * v x) =ᵐ[μg] fun x => (f x) ^ (2 : ℕ) := by
    filter_upwards [hv] with x hx
    simp [hx, pow_two]

  have hnorm_u :
      ‖u‖ ^ (2 : ℕ) = ∫ x, (gaussianNoiseOp n ρ f x) ^ (2 : ℕ) ∂μg := by
    have h1 : ‖u‖ ^ (2 : ℕ) = ⟪u, u⟫_ℝ := by
      simp [pow_two]
    have h2 : ⟪u, u⟫_ℝ = ∫ x, u x * u x ∂μg := by
      simp only [MeasureTheory.L2.inner_def, inner_real_eq_mul]
    have h3 : (∫ x, u x * u x ∂μg) = ∫ x, (gaussianNoiseOp n ρ f x) ^ (2 : ℕ) ∂μg := by
      simpa using (MeasureTheory.integral_congr_ae hu_mul)
    exact h1.trans (h2.trans h3)

  have hnorm_v : ‖v‖ ^ (2 : ℕ) = ∫ x, (f x) ^ (2 : ℕ) ∂μg := by
    have h1 : ‖v‖ ^ (2 : ℕ) = ⟪v, v⟫_ℝ := by
      simp [pow_two]
    have h2 : ⟪v, v⟫_ℝ = ∫ x, v x * v x ∂μg := by
      simp only [MeasureTheory.L2.inner_def, inner_real_eq_mul]
    have h3 : (∫ x, v x * v x ∂μg) = ∫ x, (f x) ^ (2 : ℕ) ∂μg := by
      simpa using (MeasureTheory.integral_congr_ae hv_mul)
    exact h1.trans (h2.trans h3)

  have h_int :
      (∫ x, (gaussianNoiseOp n ρ f x) ^ (2 : ℕ) ∂μg) ≤ ∫ x, (f x) ^ (2 : ℕ) ∂μg :=
    integral_sq_gaussianNoiseOp_le (n := n) (ρ := ρ) hρ_sq f hf_meas hf_bdd

  have hsq : ‖u‖ ^ (2 : ℕ) ≤ ‖v‖ ^ (2 : ℕ) := by
    simpa [hnorm_u, hnorm_v] using h_int

  have habs : |‖u‖| ≤ |‖v‖| :=
    (sq_le_sq).1 (by simpa [pow_two] using hsq)
  have hle : ‖u‖ ≤ ‖v‖ := by
    simpa [abs_of_nonneg (norm_nonneg u), abs_of_nonneg (norm_nonneg v)] using habs
  exact hle

end

end
