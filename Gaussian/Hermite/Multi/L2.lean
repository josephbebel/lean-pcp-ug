import Gaussian.Measure.Mean
import Gaussian.Hermite.Multi.Normalized
import Gaussian.Hermite.Multi.Orthogonal

/-!
# Multivariate Hermite polynomials in `L²(γⁿ)`

The normalized Hermite polynomials as an orthonormal family `hermiteL2` in `L²(γⁿ)`, with
Bessel's inequality and a Parseval identity under a density hypothesis.
-/

namespace Gaussian
open BigOperators Polynomial ProbabilityTheory MeasureTheory
open scoped InnerProductSpace

/-- On `ℝ`, the real inner product is multiplication. -/
lemma inner_real_eq_mul (x y : ℝ) : inner ℝ x y = x * y := by
  have hx' : ⟪x • (1 : ℝ), y⟫_ℝ = x * ⟪(1 : ℝ), y⟫_ℝ := by
    simpa only [smul_eq_mul, mul_one] using (real_inner_smul_left (x := (1 : ℝ)) (y := y) (r := x))
  have hy' : ⟪(1 : ℝ), y • (1 : ℝ)⟫_ℝ = y * ⟪(1 : ℝ), (1 : ℝ)⟫_ℝ := by
    simpa only [smul_eq_mul, mul_one, inner_self_eq_norm_sq_to_K, one_mem,
      CStarRing.norm_of_mem_unitary, Real.ringHom_apply, one_pow] using
      (real_inner_smul_right (x := (1 : ℝ)) (y := (1 : ℝ)) (r := y))
  have h11 : ⟪(1 : ℝ), (1 : ℝ)⟫_ℝ = 1 := by
    simp only [inner_self_eq_norm_sq_to_K, one_mem, CStarRing.norm_of_mem_unitary,
      Real.ringHom_apply, one_pow]
  calc
    ⟪x, y⟫_ℝ = ⟪x • (1 : ℝ), y⟫_ℝ := by simp
    _ = x * ⟪(1 : ℝ), y⟫_ℝ := hx'
    _ = x * ⟪(1 : ℝ), y • (1 : ℝ)⟫_ℝ := by simp
    _ = x * (y * ⟪(1 : ℝ), (1 : ℝ)⟫_ℝ) := by rw [hy']
    _ = x * (y * 1) := by simp only [inner_self_eq_norm_sq_to_K, one_mem,
      CStarRing.norm_of_mem_unitary, Real.ringHom_apply, one_pow, mul_one]
    _ = x * y := by ring

/-- The normalized multivariate Hermite polynomial as an `L²(γⁿ)` function. -/
noncomputable def hermiteL2 (α : Fin n → ℕ) : (Fin n → ℝ) →₂[_root_.gaussianPi n] ℝ :=
  (hermiteNormalizedMulti_memLp_two_gaussianPi (n := n) α).toLp
    (hermiteNormalizedMulti (n := n) α)

/-- The normalized Hermite polynomials `hermiteL2 α` form an orthonormal family in `L²(γⁿ)`. -/
theorem hermiteL2_orthonormal : Orthonormal ℝ (hermiteL2 (n := n)) := by
  classical
  rw [orthonormal_iff_ite]
  intro α β
  -- Expand the `L²` inner product and reduce to the already-proved integral orthonormality.
  have hα :
      (hermiteL2 (n := n) α : (Fin n → ℝ) → ℝ) =ᵐ[_root_.gaussianPi n]
        hermiteNormalizedMulti (n := n) α :=
    MeasureTheory.MemLp.coeFn_toLp (hermiteNormalizedMulti_memLp_two_gaussianPi (n := n) α)
  have hβ :
      (hermiteL2 (n := n) β : (Fin n → ℝ) → ℝ) =ᵐ[_root_.gaussianPi n]
        hermiteNormalizedMulti (n := n) β :=
    MeasureTheory.MemLp.coeFn_toLp (hermiteNormalizedMulti_memLp_two_gaussianPi (n := n) β)
  have hmul :
      (fun x => (hermiteL2 (n := n) α x) * (hermiteL2 (n := n) β x)) =ᵐ[_root_.gaussianPi n]
        fun x => hermiteNormalizedMulti (n := n) α x * hermiteNormalizedMulti (n := n) β x :=
    hα.mul hβ
  simp only [L2.inner_def, inner_real_eq_mul]
  have :
      (∫ x, (hermiteL2 (n := n) α x) * (hermiteL2 (n := n) β x) ∂(_root_.gaussianPi n)) =
        ∫ x, hermiteNormalizedMulti (n := n) α x * hermiteNormalizedMulti (n := n) β x ∂(_root_.gaussianPi n) :=
    MeasureTheory.integral_congr_ae hmul
  simpa only [this, hermiteNormalizedMulti] using hermiteMulti_orthonormal (n := n) α β

/-- Bessel's inequality for the Hermite family: `Σ_α ⟨Ĥ_α, f⟩² ≤ ‖f‖²` for every `f ∈ L²(γⁿ)`. -/
theorem hermiteL2_bessel (f : (Fin n → ℝ) →₂[_root_.gaussianPi n] ℝ) :
    (∑' α : Fin n → ℕ, ‖⟪hermiteL2 (n := n) α, f⟫_ℝ‖ ^ 2) ≤ ‖f‖ ^ 2 :=
by
  simpa only [Real.norm_eq_abs, sq_abs] using
    (hermiteL2_orthonormal (n := n)).tsum_inner_products_le f

/-- Parseval's identity `Σ_α ⟨Ĥ_α, f⟩² = ‖f‖²`, assuming the span of the Hermite family is
dense in `L²(γⁿ)` (hypothesis `h_dense`). The density is proved as `hermiteL2_dense_span` in
`Gaussian.Hermite.Expansion.Completeness`. -/
theorem hermiteL2_parseval
    (f : (Fin n → ℝ) →₂[_root_.gaussianPi n] ℝ)
    (h_dense : ⊤ ≤ (Submodule.span ℝ (Set.range (hermiteL2 (n := n)))).topologicalClosure) :
    (∑' α : Fin n → ℕ, ‖⟪hermiteL2 (n := n) α, f⟫_ℝ‖ ^ 2) = ‖f‖ ^ 2 := by
  classical
  let b :
      HilbertBasis (Fin n → ℕ) ℝ ((Fin n → ℝ) →₂[_root_.gaussianPi n] ℝ) :=
    HilbertBasis.mk (hermiteL2_orthonormal (n := n)) h_dense
  have hb_fun : (fun α => b α) = hermiteL2 (n := n) := by
    dsimp only [b]
    exact HilbertBasis.coe_mk (hermiteL2_orthonormal (n := n)) h_dense
  have hb_apply (α : Fin n → ℕ) : b α = hermiteL2 (n := n) α := by
    exact congrArg (fun v => v α) hb_fun

  have h := HilbertBasis.tsum_inner_mul_inner (b := b) f f

  have h_sum_b :
      (∑' α : Fin n → ℕ, ‖⟪b α, f⟫_ℝ‖ ^ 2) = ‖f‖ ^ 2 := by
    have hterm :
        (∑' α : Fin n → ℕ, ‖⟪b α, f⟫_ℝ‖ ^ 2) =
          ∑' α : Fin n → ℕ, ⟪f, b α⟫_ℝ * ⟪b α, f⟫_ℝ := by
      refine (tsum_congr ?_)
      intro α
      simp only [real_inner_comm, Real.norm_eq_abs, pow_two, abs_mul_abs_self]
    calc
      (∑' α : Fin n → ℕ, ‖⟪b α, f⟫_ℝ‖ ^ 2)
          = ∑' α : Fin n → ℕ, ⟪f, b α⟫_ℝ * ⟪b α, f⟫_ℝ := hterm
      _ = ⟪f, f⟫_ℝ := by simpa only [inner_self_eq_norm_sq_to_K, Real.ringHom_apply] using h
      _ = ‖f‖ ^ 2 := by simp only [inner_self_eq_norm_sq_to_K, Real.ringHom_apply]

  have h_change :
      (∑' α : Fin n → ℕ, ‖⟪hermiteL2 (n := n) α, f⟫_ℝ‖ ^ 2) =
        ∑' α : Fin n → ℕ, ‖⟪b α, f⟫_ℝ‖ ^ 2 := by
    refine (tsum_congr ?_)
    intro α
    simp only [Real.norm_eq_abs, sq_abs, hb_apply α]

  calc
    (∑' α : Fin n → ℕ, ‖⟪hermiteL2 (n := n) α, f⟫_ℝ‖ ^ 2)
        = ∑' α : Fin n → ℕ, ‖⟪b α, f⟫_ℝ‖ ^ 2 := h_change
    _ = ‖f‖ ^ 2 := h_sum_b
end Gaussian
