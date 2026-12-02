import UniqueGames.EldanMoshkovitz.Taylor.GaussianSource
import UniqueGames.EldanMoshkovitz.Taylor.SphereSingular

/-!
# The singular Taylor remainder against Gaussian weights

For Proposition 6.2.1 of Eldan–Moshkovitz, *Reduction From Non-Unique Games To Boolean Unique
Games*, this file transfers the spherical bound
`exists_sphere_invSqrt_polynomial_remainder_quadratic_form_le` on the Taylor remainder of
`(1 − ρ²)^{-1/2}` to Gaussian vectors with radial weights `‖x‖^a ‖y‖^b`.  By polar factorization
the radial weights contribute the exact factors `E‖x‖^a · E‖y‖^b`, and the angular part keeps its
order-`M` decay; this is what the `O_k(n⁻²)` bound in Proposition 6.2.1 needs.
-/

namespace UniqueGames.EldanMoshkovitz

open scoped BigOperators InnerProductSpace Topology
open BigOperators Finset MeasureTheory ProbabilityTheory Matrix Filter

noncomputable section

/-- For `M ≥ 2`, `m ≥ 16M` and a measurable `0`-homogeneous `f ∈ L²(γ)` on `ℝᵐ⁺¹`, there are a
polynomial `p` of degree `≤ 2M` and `C ≥ 0` such that
`|f(x)| |f(y)| ‖x‖^a ‖y‖^b |(1 − ρ²)^{-1/2} − p(ρ)|`, with `ρ = ⟨y/‖y‖, x/‖x‖⟩`, is integrable
for `γ ⊗ γ` and its integral is at most `E‖x‖^a · E‖y‖^b · ‖f‖²₂ · C · (decay in M)`, the decay
factor being that of `exists_sphere_invSqrt_polynomial_remainder_quadratic_form_le`. -/
theorem exists_gaussian_invSqrt_polynomial_remainder_radial_pow_le
    {m M a b : ℕ} (hM : 2 ≤ M) (hm : 16 * M ≤ m)
    {f : (Fin (m + 1) → ℝ) → ℝ} (hfmeas : Measurable f)
    (hf : MemLp f 2 (gaussianPi (m + 1))) (hhom : IsZeroHomogeneous f) :
    ∃ p : Polynomial ℝ, ∃ C : ℝ, 0 ≤ C ∧ p.natDegree ≤ 2 * M ∧
      Integrable
        (fun z : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) =>
          |f z.1| * |f z.2| * radialNorm z.1 ^ a * radialNorm z.2 ^ b *
            |(Real.sqrt (max
                (1 - (normalizePi z.2 ⬝ᵥ normalizePi z.1) ^ 2) 0))⁻¹ -
              p.eval (normalizePi z.2 ⬝ᵥ normalizePi z.1)|)
        ((gaussianPi (m + 1)).prod (gaussianPi (m + 1))) ∧
      (∫ z : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ),
          |f z.1| * |f z.2| * radialNorm z.1 ^ a * radialNorm z.2 ^ b *
            |(Real.sqrt (max
                (1 - (normalizePi z.2 ⬝ᵥ normalizePi z.1) ^ 2) 0))⁻¹ -
              p.eval (normalizePi z.2 ⬝ᵥ normalizePi z.1)|
          ∂((gaussianPi (m + 1)).prod (gaussianPi (m + 1))) ≤
        (∫ x, radialNorm x ^ a ∂(gaussianPi (m + 1))) *
          (∫ y, radialNorm y ^ b ∂(gaussianPi (m + 1))) *
          (∫ x, |f x| ^ 2 ∂(gaussianPi (m + 1))) *
          (C *
            ((2 / (m : ℝ)) ^ M * (4 * ((2 * M).factorial : ℝ)) +
              (Real.sqrt (4 * ((8 * M).factorial : ℝ)) *
                Real.sqrt ((2 / ((m + 1 : ℕ) : ℝ)) ^ (4 * M))) ^
                  (1 / (2 : ℝ))))) := by
  have hfSphere : MemLp f 2 (sphereLaw (m + 1)) := by
    simpa using
      (memLp_sphereLaw_of_memLp_gaussian_zeroHomogeneous
        (n := m + 1) (by omega) f hf hfmeas hhom)
  obtain ⟨p, C, hC, hpdeg, hangular⟩ :=
    exists_sphere_invSqrt_polynomial_remainder_quadratic_form_le
      M hM
  obtain ⟨hangularInt, hangularBound⟩ := hangular hm hfmeas hfSphere
  refine ⟨p, C, hC, hpdeg, ?_⟩
  let G : (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ) → ℝ := fun θ φ =>
    |f θ| * |f φ| *
      |(Real.sqrt (max (1 - (φ ⬝ᵥ θ) ^ 2) 0))⁻¹ - p.eval (φ ⬝ᵥ θ)|
  let W : ((Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) → ℝ := fun z =>
    G (normalizePi z.1) (normalizePi z.2) *
      radialNorm z.1 ^ a * radialNorm z.2 ^ b
  let E : ((Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) → ℝ := fun z =>
    |f z.1| * |f z.2| * radialNorm z.1 ^ a * radialNorm z.2 ^ b *
      |(Real.sqrt (max
          (1 - (normalizePi z.2 ⬝ᵥ normalizePi z.1) ^ 2) 0))⁻¹ -
        p.eval (normalizePi z.2 ⬝ᵥ normalizePi z.1)|
  have hGmeas : Measurable
      (fun z : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) => G z.1 z.2) := by
    dsimp [G]
    fun_prop
  have hGint : Integrable
      (fun z : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) => G z.1 z.2)
      ((sphereLaw (m + 1)).prod (sphereLaw (m + 1))) := by
    simpa [G] using hangularInt
  have hWint : Integrable W
      ((gaussianPi (m + 1)).prod (gaussianPi (m + 1))) := by
    simpa [W] using
      (integrable_prod_normalizePi_mul_radialNorm_pow
        (N := m + 1) (a := a) (b := b) (by omega) hGmeas hGint)
  have hnonzero : ∀ᵐ z : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)
      ∂((gaussianPi (m + 1)).prod (gaussianPi (m + 1))),
      z.1 ≠ 0 ∧ z.2 ≠ 0 := by
    have hset : MeasurableSet
        {z : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) |
          z.1 ≠ 0 ∧ z.2 ≠ 0} := by
      exact (measurableSet_eq_fun measurable_fst measurable_const).compl.inter
        (measurableSet_eq_fun measurable_snd measurable_const).compl
    apply (Measure.ae_prod_iff_ae_ae hset).2
    filter_upwards [ae_ne_zero_gaussianPi (n := m + 1) (by omega)] with x hx
    filter_upwards [ae_ne_zero_gaussianPi (n := m + 1) (by omega)] with y hy
    exact ⟨hx, hy⟩
  have hEW : E =ᵐ[(gaussianPi (m + 1)).prod (gaussianPi (m + 1))] W := by
    filter_upwards [hnonzero] with z hz
    dsimp [E, W, G]
    rw [hhom.comp_normalizePi hz.1, hhom.comp_normalizePi hz.2]
    ring
  have hEint : Integrable E
      ((gaussianPi (m + 1)).prod (gaussianPi (m + 1))) := hWint.congr hEW.symm
  refine ⟨by simpa [E] using hEint, ?_⟩
  have hfactor :
      ∫ z, W z ∂((gaussianPi (m + 1)).prod (gaussianPi (m + 1))) =
        (∫ x, radialNorm x ^ a ∂(gaussianPi (m + 1))) *
          (∫ y, radialNorm y ^ b ∂(gaussianPi (m + 1))) *
            ∫ θ, ∫ φ, G θ φ ∂(sphereLaw (m + 1)) ∂(sphereLaw (m + 1)) := by
    rw [MeasureTheory.integral_prod _ hWint]
    simpa [W] using
      (integral_prod_normalizePi_mul_radialNorm_pow_of_nonneg
        (N := m + 1) (a := a) (b := b) (by omega) hGmeas hGint
        (by intro θ φ; dsimp [G]; positivity))
  have hmass :
      (∫ x, |f x| ^ 2 ∂(sphereLaw (m + 1))) =
        ∫ x, |f x| ^ 2 ∂(gaussianPi (m + 1)) := by
    simpa using
      (integral_sq_sphereLaw_eq_integral_sq_gaussianPi
        (n := m + 1) (by omega) hhom hfmeas.aestronglyMeasurable)
  have hradA : 0 ≤ ∫ x, radialNorm x ^ a ∂(gaussianPi (m + 1)) :=
    integral_nonneg (fun x => pow_nonneg (Real.sqrt_nonneg _) _)
  have hradB : 0 ≤ ∫ y, radialNorm y ^ b ∂(gaussianPi (m + 1)) :=
    integral_nonneg (fun y => pow_nonneg (Real.sqrt_nonneg _) _)
  have hangularBoundIter :
      (∫ θ, ∫ φ, G θ φ ∂(sphereLaw (m + 1)) ∂(sphereLaw (m + 1))) ≤
        (∫ x, |f x| ^ 2 ∂(sphereLaw (m + 1))) *
          (C *
            ((2 / (m : ℝ)) ^ M * (4 * ((2 * M).factorial : ℝ)) +
              (Real.sqrt (4 * ((8 * M).factorial : ℝ)) *
                Real.sqrt ((2 / ((m + 1 : ℕ) : ℝ)) ^ (4 * M))) ^
                  (1 / (2 : ℝ)))) := by
    rw [← MeasureTheory.integral_prod _ hGint]
    simpa [G, mul_assoc] using hangularBound
  change ∫ z, E z ∂((gaussianPi (m + 1)).prod (gaussianPi (m + 1))) ≤ _
  calc
    ∫ z, E z ∂((gaussianPi (m + 1)).prod (gaussianPi (m + 1))) =
        ∫ z, W z ∂((gaussianPi (m + 1)).prod (gaussianPi (m + 1))) :=
      integral_congr_ae hEW
    _ = (∫ x, radialNorm x ^ a ∂(gaussianPi (m + 1))) *
          (∫ y, radialNorm y ^ b ∂(gaussianPi (m + 1))) *
            ∫ θ, ∫ φ, G θ φ ∂(sphereLaw (m + 1)) ∂(sphereLaw (m + 1)) := hfactor
    _ ≤ (∫ x, radialNorm x ^ a ∂(gaussianPi (m + 1))) *
          (∫ y, radialNorm y ^ b ∂(gaussianPi (m + 1))) *
          ((∫ x, |f x| ^ 2 ∂(sphereLaw (m + 1))) *
            (C *
              ((2 / (m : ℝ)) ^ M * (4 * ((2 * M).factorial : ℝ)) +
                (Real.sqrt (4 * ((8 * M).factorial : ℝ)) *
                  Real.sqrt ((2 / ((m + 1 : ℕ) : ℝ)) ^ (4 * M))) ^
                    (1 / (2 : ℝ))))) := by
      apply mul_le_mul_of_nonneg_left
      · exact hangularBoundIter
      · exact mul_nonneg hradA hradB
    _ = _ := by
      rw [hmass]
      ring

end

end UniqueGames.EldanMoshkovitz
