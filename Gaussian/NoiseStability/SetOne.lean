import Gaussian.NoiseStability.Basic
import Gaussian.NoiseStability.BorellDefs

/-!
# Set noise stability at `ρ = 1`

`Stab_1(A) = γⁿ(A)` for measurable `A`: at `ρ = 1` the correlated pair is `(X, X)`.
-/

namespace Gaussian
open Gaussian Classical

/-- At `ρ = 1`, set noise stability equals Gaussian measure: `Stab_1(A) = γⁿ(A)` for measurable
`A`.

At `ρ = 1` the coupling `(z₁, z₂) ↦ (z₁, z₁ + √(1-1) z₂) = (z₁, z₁)` is diagonal, so `Y = X` and
`Stab_1(A) = E[1_A(X) 1_A(X)] = E[1_A(X)] = γⁿ(A)`.
-/
lemma gaussianNoiseStabilitySet_one {n : ℕ} (A : Set (Fin n → ℝ)) (hA : MeasurableSet A) :
    gaussianNoiseStabilitySet A 1 = gaussianMeasure A := by
  unfold gaussianNoiseStabilitySet gaussianNoiseStabilitySet' gaussianNoiseStability
  unfold gaussianMeasure gaussianMeasure'
  simp only [setIndicator']

  let γ := ProbabilityTheory.gaussianReal 0 1
  let γn := MeasureTheory.Measure.pi (fun _ : Fin n => γ)
  let μn := MeasureTheory.Measure.pi (fun _ : Fin n => bivariateGaussian 1)

  -- For the indicator `f = 1_A`, `f(x) f(x) = f(x)`.
  have h_indicator_sq : ∀ x : Fin n → ℝ,
      (if x ∈ A then (1:ℝ) else 0) * (if x ∈ A then (1:ℝ) else 0) =
      (if x ∈ A then (1:ℝ) else 0) := by
    intro x; by_cases hx : x ∈ A <;> simp [hx]

  -- The coupling at ρ=1 sends (z₁, z₂) ↦ (z₁, z₁) since √(1-1) = 0
  have h_coupling_diag : ∀ z : ℝ × ℝ, gaussianCoupling 1 z = (z.1, z.1) := by
    intro z
    exact gaussianCoupling_at_one z

  -- `bivariateGaussian 1 = (γ.prod γ).map (fun z => (z.1, z.1))`.
  have h_bivar_diag : bivariateGaussian 1 = (γ.prod γ).map (fun z => (z.1, z.1)) := by
    unfold bivariateGaussian
    congr 1
    ext z : 1
    exact h_coupling_diag z

  -- The componentwise diagonal map `diag(z) i = ((z i).1, (z i).1)`.
  let diagMap : (Fin n → ℝ × ℝ) → (Fin n → ℝ × ℝ) := fun z i => ((z i).1, (z i).1)

  -- The two coordinate projections.
  let fstMap : (Fin n → ℝ × ℝ) → (Fin n → ℝ) := fun xy i => (xy i).1
  let sndMap : (Fin n → ℝ × ℝ) → (Fin n → ℝ) := fun xy i => (xy i).2

  -- On the image of the diagonal map the two projections agree.
  have h_fst_eq_snd_diag : ∀ z : Fin n → ℝ × ℝ, fstMap (diagMap z) = sndMap (diagMap z) := by
    intro z
    ext i
    simp only [fstMap, sndMap, diagMap]

  -- The diagonal coupling makes the two indicators equal. Push the product
  -- measure through diagMap, then through fstMap, to obtain the Gaussian
  -- integral of one indicator. Measurability of A identifies it with γn(A).

  -- Measurability of the maps
  have h_fst_meas : Measurable fstMap := Measurable.of_eval (fun i => measurable_fst.comp (measurable_pi_apply i))
  have h_snd_meas : Measurable sndMap := Measurable.of_eval (fun i => measurable_snd.comp (measurable_pi_apply i))

  let integrand : (Fin n → ℝ × ℝ) → ℝ :=
    fun xy => (if fstMap xy ∈ A then (1:ℝ) else 0) * (if sndMap xy ∈ A then (1:ℝ) else 0)

  -- The integrand when the two projections agree.
  let integrand_simple : (Fin n → ℝ × ℝ) → ℝ :=
    fun xy => if fstMap xy ∈ A then (1:ℝ) else 0

  -- The integrands agree when fstMap = sndMap
  have h_integrand_eq : ∀ xy, fstMap xy = sndMap xy → integrand xy = integrand_simple xy := by
    intro xy h_eq
    simp only [integrand, integrand_simple]
    rw [h_eq]
    exact h_indicator_sq (sndMap xy)

  -- Product measures commute with componentwise diagonal maps.
  let baseμ := MeasureTheory.Measure.pi (fun _ : Fin n => γ.prod γ)

  -- diagMap is measurable
  have h_diag_meas : Measurable diagMap := by
    apply Measurable.of_eval
    intro i
    exact (measurable_fst.comp (measurable_pi_apply i)).prodMk
          (measurable_fst.comp (measurable_pi_apply i))

  -- gaussianCoupling 1 = fun z => (z.1, z.1)
  have h_coupling_eq_diag : (gaussianCoupling 1 : (ℝ × ℝ) → ℝ × ℝ) =
      fun z : ℝ × ℝ => (z.1, z.1) := by
    funext z
    exact h_coupling_diag z

  -- μn equals baseμ.map diagMap by pi_map_pi
  have h_μn_eq : μn = baseμ.map diagMap := by
    show MeasureTheory.Measure.pi (fun _ : Fin n => bivariateGaussian 1) =
         (MeasureTheory.Measure.pi (fun _ : Fin n => γ.prod γ)).map diagMap
    -- Each factor: bivariateGaussian 1 = (γ.prod γ).map (gaussianCoupling 1)
    --                                  = (γ.prod γ).map (fun z => (z.1, z.1))
    -- By pi_map_pi: = (Measure.pi (fun _ => γ.prod γ)).map (fun x i => f (x i))
    have h_each : ∀ i : Fin n, bivariateGaussian 1 = (γ.prod γ).map (fun z => (z.1, z.1)) := by
      intro i
      exact h_bivar_diag
    conv_lhs =>
      congr
      ext i
      rw [h_each i]
    have h_diag_map_comp : diagMap = (fun z i => (fun p : ℝ × ℝ => (p.1, p.1)) (z i)) := rfl
    rw [h_diag_map_comp]
    symm
    have := @MeasureTheory.Measure.pi_map_pi (Fin n) _ (fun _ => ℝ × ℝ) (fun _ => ℝ × ℝ)
              (fun _ => inferInstance) (fun _ => γ.prod γ)
              (fun _ => inferInstance) (fun _ => fun p => (p.1, p.1))
              (fun _ => inferInstance)
    exact this (fun i => (measurable_fst.prodMk measurable_fst).aemeasurable)

  -- `integrand (diagMap z) = integrand_simple (diagMap z)`,
  -- because `fstMap (diagMap z) = sndMap (diagMap z)`.
  have h_comp_eq : ∀ z, integrand (diagMap z) = integrand_simple (diagMap z) := by
    intro z
    apply h_integrand_eq
    exact h_fst_eq_snd_diag z

  have h_simple_diagMap : ∀ z, integrand_simple (diagMap z) = (if fstMap z ∈ A then (1:ℝ) else 0) := by
    intro z
    simp only [integrand_simple, fstMap, diagMap]

  -- So (integrand ∘ diagMap) z = (if fstMap z ∈ A then 1 else 0)
  have h_integrand_comp : ∀ z, integrand (diagMap z) = (if fstMap z ∈ A then (1:ℝ) else 0) := by
    intro z
    rw [h_comp_eq, h_simple_diagMap]

  -- `baseμ.map fstMap = γn`, by `pi_map_pi` and `(γ.prod γ).map Prod.fst = γ`.

  have h_γ_prob : MeasureTheory.IsProbabilityMeasure γ := inferInstance

  have h_fst_marginal : (γ.prod γ).map Prod.fst = γ := by
    rw [MeasureTheory.Measure.map_fst_prod]
    simp [MeasureTheory.measure_univ]

  have h_baseμ_map_fst : baseμ.map fstMap = γn := by
    show (MeasureTheory.Measure.pi (fun _ : Fin n => γ.prod γ)).map fstMap =
         MeasureTheory.Measure.pi (fun _ : Fin n => γ)
    have h_fst_map_comp : fstMap = (fun z i => Prod.fst (z i)) := rfl
    rw [h_fst_map_comp]
    rw [MeasureTheory.Measure.pi_map_pi]
    · congr 1
      funext i
      exact h_fst_marginal
    · intro i
      exact measurable_fst.aemeasurable

  -- The computation:
  -- ∫ integrand ∂μn
  -- = ∫ integrand ∂(baseμ.map diagMap)                          [by h_μn_eq]
  -- = ∫ (integrand ∘ diagMap) ∂baseμ                            [by integral_map]
  -- = ∫ (fun z => if fstMap z ∈ A then 1 else 0) ∂baseμ         [by h_integrand_comp]
  -- = ∫ (fun x => if x ∈ A then 1 else 0) ∂(baseμ.map fstMap)   [by integral_map backwards]
  -- = ∫ (fun x => if x ∈ A then 1 else 0) ∂γn                   [by h_baseμ_map_fst]
  -- = (γn A).toReal                                              [by integral_indicator_one]

  -- Measurability of the integrand, for `integral_map`.
  have h_integrand_meas : Measurable integrand := by
    apply Measurable.mul
    · exact Measurable.ite (hA.preimage h_fst_meas) measurable_const measurable_const
    · exact Measurable.ite (hA.preimage h_snd_meas) measurable_const measurable_const

  calc ∫ xy, (if fstMap xy ∈ A then (1:ℝ) else 0) * (if sndMap xy ∈ A then (1:ℝ) else 0) ∂μn
      = ∫ xy, integrand xy ∂μn := by rfl
    _ = ∫ xy, integrand xy ∂(baseμ.map diagMap) := by rw [h_μn_eq]
    _ = ∫ z, integrand (diagMap z) ∂baseμ := by
        apply MeasureTheory.integral_map h_diag_meas.aemeasurable
        exact h_integrand_meas.aestronglyMeasurable
    _ = ∫ z, (if fstMap z ∈ A then (1:ℝ) else 0) ∂baseμ := by
        congr 1
        ext z
        exact h_integrand_comp z
    _ = ∫ x, (if x ∈ A then (1:ℝ) else 0) ∂(baseμ.map fstMap) := by
        symm
        apply MeasureTheory.integral_map h_fst_meas.aemeasurable
        exact (Measurable.ite hA measurable_const measurable_const).aestronglyMeasurable
    _ = ∫ x, (if x ∈ A then (1:ℝ) else 0) ∂γn := by rw [h_baseμ_map_fst]
    _ = ∫ x, A.indicator (fun _ => (1:ℝ)) x ∂γn := by
        congr 1
    _ = γn.real A := MeasureTheory.integral_indicator_one hA
    _ = (γn A).toReal := rfl
end Gaussian
