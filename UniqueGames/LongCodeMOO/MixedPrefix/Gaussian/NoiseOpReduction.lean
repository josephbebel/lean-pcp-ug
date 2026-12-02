import UniqueGames.LongCodeMOO.MixedPrefix.Gaussian.NoiseReduction
import UniqueGames.LongCodeMOO.Gaussian.Witness
import Gaussian.Hermite.Multi.NoiseOp

/-!
# Finite-Hermite cubic bound from Ornstein–Uhlenbeck hypercontractivity

This file derives the noise-form finite-Hermite cubic bound for the Gaussian last-coordinate
block from the Ornstein–Uhlenbeck hypercontractive inequality `‖U_{1/√2} f‖₃ ≤ ‖f‖₂` for
measurable square-integrable `f` on Gaussian space.

The Hermite part of the argument is separated from the analytic one: the inequality is applied
to an explicit finite Hermite sum, and the eigenvalue formula
`U_ρ H_α = ρ^{|α|} H_α` (`noiseOp_hermiteNormalizedMulti`) identifies the left-hand side.
-/

namespace UniqueGames
section

open scoped BigOperators
open MeasureTheory Gaussian

noncomputable section

/-- Gaussian hypercontractivity from `L²` to `L³` at noise rate `1/√2`: for every `n` and every
measurable `f` with `f²` integrable under the standard Gaussian on `ℝⁿ`,
`E|U_{1/√2} f|³ ≤ (E f²)^{3/2}`. It is used as a hypothesis in this file. -/
def MooGaussianNoiseOpHypercontractiveSqrtTwo : Prop :=
  ∀ {n : ℕ} (f : (Fin n → ℝ) → ℝ),
    Measurable f →
    Integrable (fun z => (f z) ^ (2 : ℕ))
      (Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) →
    Gaussian.gaussianMean n (fun z => |noiseOp (1 / Real.sqrt 2) f z| ^ (3 : ℕ)) ≤
      (Gaussian.gaussianMean n (fun z => (f z) ^ (2 : ℕ))) ^ (3 / 2 : ℝ)

/-- Normalized multivariate Hermite polynomials are eigenfunctions of the noise operator:
`U_ρ H_α = ρ^{|α|} H_α` for `0 ≤ ρ ≤ 1`. -/
lemma noiseOp_hermiteNormalizedMulti
    {n : ℕ} (α : Fin n → ℕ) (ρ : ℝ) (hρ : 0 ≤ ρ ∧ ρ ≤ 1) (x : Fin n → ℝ) :
    noiseOp ρ (hermiteNormalizedMulti (n := n) α) x =
      ρ ^ multiDegree (n := n) α * hermiteNormalizedMulti (n := n) α x := by
  let K : ℝ := ∏ i : Fin n, Real.sqrt ((α i).factorial : ℝ)
  have hK_ne : K ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr ?_
    intro i hi
    exact Real.sqrt_ne_zero'.2 (by exact_mod_cast Nat.factorial_pos (α i))
  have hconst :
      noiseOp ρ (hermiteNormalizedMulti (n := n) α) x
        =
      K⁻¹ *
        noiseOp ρ (hermiteMulti (n := n) α) x := by
    unfold noiseOp hermiteNormalizedMulti
    rw [show (fun z : Fin n → ℝ =>
        hermiteMulti (n := n) α
          (fun i => ρ * x i + Real.sqrt (1 - ρ ^ 2) * z i) / K)
          =
        (fun z : Fin n → ℝ =>
          K⁻¹ *
            hermiteMulti (n := n) α
              (fun i => ρ * x i + Real.sqrt (1 - ρ ^ 2) * z i)) by
        funext z
        field_simp [K, hK_ne]]
    rw [MeasureTheory.integral_const_mul]
  rw [hconst, noiseOp_hermiteMulti (n := n) α ρ hρ x]
  simp [K, hermiteNormalizedMulti, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]

lemma integrable_hermiteNormalizedMulti_affine_gaussianPi
    {n : ℕ} (α : Fin n → ℕ) (ρ σ : ℝ) (x : Fin n → ℝ) :
    Integrable
      (fun z : Fin n → ℝ =>
        hermiteNormalizedMulti (n := n) α
          (fun i => ρ * x i + σ * z i))
      (_root_.gaussianPi n) := by
  have h_inner :
      Integrable
        (fun z : Fin n → ℝ =>
          hermiteMulti (n := n) α
            (fun i => ρ * x i + σ * z i))
        (_root_.gaussianPi n) := by
    simp only [hermiteMulti, _root_.gaussianPi]
    exact Integrable.fintype_prod
      (μ := fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
      (f := fun i z => Polynomial.aeval (ρ * x i + σ * z) (Polynomial.hermite (α i)))
      (fun i => hermite_composed_integrable_gaussianReal (α i) (ρ * x i) σ)
  simpa [hermiteNormalizedMulti, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]
    using h_inner.const_mul
      ((∏ i : Fin n, Real.sqrt ((α i).factorial : ℝ))⁻¹)

/-- The noise operator acts on a finite Hermite sum by scaling each coefficient `c_i` by
`ρ^{|α_i|}`. -/
lemma noiseOp_mooFiniteHermiteSum
    {n : ℕ} {ι : Type*} [Fintype ι]
    (ρ : ℝ) (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (s : Finset ι) (α : ι → Fin n → ℕ) (c : ι → ℝ) (x : Fin n → ℝ) :
    noiseOp ρ (mooFiniteHermiteSum (n := n) s α c) x =
      mooFiniteHermiteSum (n := n) s α
        (fun i => ρ ^ multiDegree (n := n) (α i) * c i) x := by
  unfold mooFiniteHermiteSum noiseOp
  rw [MeasureTheory.integral_finsetSum]
  ·
    refine Finset.sum_congr rfl ?_
    intro i hi
    rw [MeasureTheory.integral_const_mul]
    change c i * noiseOp ρ (hermiteNormalizedMulti (n := n) (α i)) x =
      (ρ ^ multiDegree (n := n) (α i) * c i) * hermiteNormalizedMulti (n := n) (α i) x
    rw [noiseOp_hermiteNormalizedMulti (n := n) (α i) ρ hρ x]
    ring
  ·
    intro i hi
    exact
      (integrable_hermiteNormalizedMulti_affine_gaussianPi
        (n := n) (α i) ρ (Real.sqrt (1 - ρ ^ 2)) x).const_mul (c i)

/-- For a finite Hermite sum `P = ∑ c_j H_{α_j}`, hypercontractivity at `1/√2` gives
`E|U_{1/√2} P|³ ≤ (E P²)^{3/2}`, with `U_{1/√2} P` written out as the sum with coefficients
`(1/√2)^{|α_j|} c_j`. -/
theorem gaussianMean_abs_mooFiniteHermiteSum_noiseScaled_pow_three_le_of_noiseOp
    {n : ℕ} {ι : Type*} [Fintype ι]
    (s : Finset ι) (α : ι → Fin n → ℕ) (c : ι → ℝ)
    (hNoiseOp : MooGaussianNoiseOpHypercontractiveSqrtTwo) :
    Gaussian.gaussianMean n
      (fun z =>
        |mooFiniteHermiteSum (n := n) s α
          (fun j => ((1 / Real.sqrt 2 : ℝ) ^ multiDegree (n := n) (α j)) * c j) z| ^
          (3 : ℕ))
      ≤
    (Gaussian.gaussianMean n (fun z => (mooFiniteHermiteSum (n := n) s α c z) ^ (2 : ℕ))) ^ (3 / 2 : ℝ) := by
  have hsqrt2_nonneg : 0 ≤ (1 / Real.sqrt 2 : ℝ) := by
    positivity
  have hsqrt2_le_one : (1 / Real.sqrt 2 : ℝ) ≤ 1 := by
    have hsqrt2_ge_one : (1 : ℝ) ≤ Real.sqrt 2 := by
      exact (Real.one_le_sqrt).2 (by norm_num)
    have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
    have hsqrt2_ne : (Real.sqrt 2 : ℝ) ≠ 0 := ne_of_gt hsqrt2_pos
    field_simp [hsqrt2_ne]
    exact hsqrt2_ge_one
  have hmeas := measurable_mooFiniteHermiteSum (n := n) s α c
  have hint := integrable_sq_mooFiniteHermiteSum (n := n) s α c
  have hmain := hNoiseOp (n := n) (mooFiniteHermiteSum (n := n) s α c) hmeas hint
  have hrewrite :
      Gaussian.gaussianMean n
        (fun z =>
          |noiseOp (1 / Real.sqrt 2) (mooFiniteHermiteSum (n := n) s α c) z| ^ (3 : ℕ))
        =
      Gaussian.gaussianMean n
        (fun z =>
          |mooFiniteHermiteSum (n := n) s α
            (fun j => ((1 / Real.sqrt 2 : ℝ) ^ multiDegree (n := n) (α j)) * c j) z| ^
            (3 : ℕ)) := by
    congr 1
    funext z
    rw [noiseOp_mooFiniteHermiteSum (n := n) (ι := ι)
      (ρ := (1 / Real.sqrt 2 : ℝ))
      ⟨hsqrt2_nonneg, hsqrt2_le_one⟩ s α c z]
  rw [hrewrite] at hmain
  exact hmain

/-- Ornstein–Uhlenbeck hypercontractivity at `1/√2` implies the noise-form finite-Hermite
cubic bound `MooUniformQaryGaussianLastCoordFiniteHermiteNoiseHypercontractiveSqrtTwo q`. -/
theorem mooUniformQaryGaussianLastCoordFiniteHermiteNoiseHypercontractiveSqrtTwo_of_noiseOp
    {q : ℕ} [NeZero q]
    (hNoiseOp : MooGaussianNoiseOpHypercontractiveSqrtTwo) :
    MooUniformQaryGaussianLastCoordFiniteHermiteNoiseHypercontractiveSqrtTwo q := by
  intro R _ d i c
  let n := longCodeCanonicalGaussianDim (q := q) (R := R) d
  let s := longCodeCanonicalGaussianLastCoordBlockSupport (q := q) (R := R) d i
  let α := longCodeCanonicalGaussianLastCoordBlockMultiIndex (q := q) (R := R) d
  simpa [n, s, α] using
    gaussianMean_abs_mooFiniteHermiteSum_noiseScaled_pow_three_le_of_noiseOp
      (n := n) s α c hNoiseOp

end

end
end UniqueGames
