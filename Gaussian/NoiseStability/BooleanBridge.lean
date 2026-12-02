import Boolean.Cube.Functions
import Boolean.Fourier.Basis
import Gaussian.NoiseStability.BorellDefs
import Gaussian.Measure.ExpectedValue
import Gaussian.Calculus.Gradient.Basic
open Finset

namespace Gaussian
open Boolean

open BigOperators Real MeasureTheory Classical

variable {n r : ℕ}

/-!
# Boolean and Gaussian objects used in the invariance arguments

The moments of a uniform `±1` random variable, and definitions relating functions on the
Boolean cube `{±1}ⁿ` to Gaussian space: the multilinear extension, Boolean halfspace indicators,
the Bonami–Beckner smoothing operator, truncation to `[0, 1]`, expectations over
`ρ`-correlated Gaussian pairs, and Boolean and Gaussian probabilities of a predicate.
-/

/-- A random variable `X` taking only the values `±1`, with `Pr[X = 1] = Pr[X = -1]`, has
`E[X] = 0`, `E[X²] = 1` and `E[X⁴] = 1`. These are the moment conditions of the invariance
principle for uniform `±1` bits. -/
lemma uniform_pm1_moments {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ]
    (X : Ω → ℝ) (hX : ∀ ω, X ω = 1 ∨ X ω = -1)
    (hX_meas : Measurable X)
    (hX_sym : μ {ω | X ω = 1} = μ {ω | X ω = -1}) :
    ∫ ω, X ω ∂μ = 0 ∧ ∫ ω, (X ω)^2 ∂μ = 1 ∧ ∫ ω, (X ω)^4 ∂μ = 1 := by
  -- X² = 1 and X⁴ = 1 everywhere (since X = ±1)
  have hX_sq : ∀ ω, (X ω)^2 = 1 := fun ω => by
    cases hX ω with
    | inl h => simp [h]
    | inr h => simp [h]
  have hX_fourth : ∀ ω, (X ω)^4 = 1 := fun ω => by
    have := hX_sq ω
    calc (X ω)^4 = ((X ω)^2)^2 := by ring
      _ = 1^2 := by rw [this]
      _ = 1 := by ring
  -- The sets {X=1} and {X=-1} are measurable since X is measurable
  have hS1_meas : MeasurableSet {ω | X ω = 1} := hX_meas (measurableSet_singleton 1)
  have hS2_meas : MeasurableSet {ω | X ω = -1} := hX_meas (measurableSet_singleton (-1))
  refine ⟨?_, ?_, ?_⟩
  -- `E[X] = 0`: write `X = 1_{X=1} - 1_{X=-1}` and use linearity.
  · have hint1 : MeasureTheory.Integrable ({ω | X ω = 1}.indicator (1 : Ω → ℝ)) μ :=
      MeasureTheory.integrable_indicator_iff hS1_meas |>.mpr
        (MeasureTheory.integrableOn_const (measure_ne_top μ _))
    have hint2 : MeasureTheory.Integrable ({ω | X ω = -1}.indicator (1 : Ω → ℝ)) μ :=
      MeasureTheory.integrable_indicator_iff hS2_meas |>.mpr
        (MeasureTheory.integrableOn_const (measure_ne_top μ _))
    have heq : ∀ ω, X ω = {ω | X ω = 1}.indicator 1 ω - {ω | X ω = -1}.indicator 1 ω := fun ω => by
      cases hX ω with
      | inl h =>
        have h1 : ω ∈ {ω | X ω = 1} := h
        have h2 : ω ∉ {ω | X ω = -1} := fun hc => by
          simp only [Set.mem_ofPred_eq] at hc
          linarith
        simp only [Set.indicator_apply, h1, ↓reduceIte, Pi.one_apply, h2, sub_zero, h]
      | inr h =>
        have h1 : ω ∉ {ω | X ω = 1} := fun hc => by
          simp only [Set.mem_ofPred_eq] at hc
          linarith
        have h2 : ω ∈ {ω | X ω = -1} := h
        simp only [Set.indicator_apply, h1, ↓reduceIte, Pi.one_apply, h2, zero_sub, h]
    calc ∫ ω, X ω ∂μ
      _ = ∫ ω, ({ω | X ω = 1}.indicator 1 ω - {ω | X ω = -1}.indicator 1 ω) ∂μ :=
          MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall heq)
      _ = ∫ ω, {ω | X ω = 1}.indicator 1 ω ∂μ - ∫ ω, {ω | X ω = -1}.indicator 1 ω ∂μ :=
          MeasureTheory.integral_sub hint1 hint2
      _ = μ.real {ω | X ω = 1} - μ.real {ω | X ω = -1} := by
          rw [MeasureTheory.integral_indicator_one hS1_meas,
              MeasureTheory.integral_indicator_one hS2_meas]
      _ = 0 := by
          unfold MeasureTheory.Measure.real
          rw [hX_sym, sub_self]
  -- E[X²] = 1
  · have : (fun ω => (X ω)^2) = fun _ => (1 : ℝ) := by ext ω; exact hX_sq ω
    simp only [this, MeasureTheory.integral_const, smul_eq_mul, mul_one,
      MeasureTheory.probReal_univ]
  -- E[X⁴] = 1
  · have : (fun ω => (X ω)^4) = fun _ => (1 : ℝ) := by ext ω; exact hX_fourth ω
    simp only [this, MeasureTheory.integral_const, smul_eq_mul, mul_one,
      MeasureTheory.probReal_univ]

/-- Multilinear extension of a Boolean function to `ℝⁿ`.

For f : {-1,1}ⁿ → ℝ, the multilinear extension is the unique multilinear polynomial
that agrees with f on Boolean inputs. On `x ∈ [-1, 1]ⁿ` it is the expectation of `f` over
independent ±1 bits with means `xᵢ`. -/
noncomputable def multilinearExtension' (n : ℕ) (f : BooleanCube n → ℝ) : (Fin n → ℝ) → ℝ :=
  fun x => ∑ σ : BooleanCube n, (∏ i : Fin n, if σ i then (1 + x i)/2 else (1 - x i)/2) * f σ

/-- The Boolean halfspace indicator `1_{⟨a, ξ⟩ ≥ b}` on `{±1}ⁿ`, where `true` is read as `1` and
`false` as `-1`. -/
noncomputable def booleanHalfspaceIndicator' (n : ℕ) (a : Fin n → ℝ) (b : ℝ) : BooleanCube n → ℝ :=
  fun ξ => let xVal : Fin n → ℝ := fun i => if ξ i then 1 else -1
           if ∑ i, a i * xVal i ≥ b then 1 else 0

/-- Bonami-Beckner smoothing operator on Boolean functions.

For η ≥ 0, this dampens Fourier coefficients by e^{-η|S|}.
Equivalent to: (T_η f)(x) = E_{y~ρ(x)}[f(y)] where ρ = e^{-η}. -/
noncomputable def booleanSmooth (n : ℕ) (f : BooleanCube n → ℝ) (η : ℝ) : BooleanCube n → ℝ :=
  -- Use spectral dampening: each Fourier coefficient f̂(S) is multiplied by e^{-η|S|}
  fun x => ∑ S : Finset (Fin n), Real.exp (-η * S.card) * Cube.fhat f S * Cube.χ S x

/-- Notation for `multilinearExtension'`, with `n` implicit. -/
noncomputable abbrev multilinearExtension {n : ℕ} := @multilinearExtension' n

/-- Notation for `booleanSmooth`, with `n` implicit. -/
noncomputable abbrev smooth {n : ℕ} := @booleanSmooth n

/-- Notation for `booleanHalfspaceIndicator'`, with `n` implicit. -/
noncomputable abbrev booleanHalfspaceIndicator {n : ℕ} := @booleanHalfspaceIndicator' n

/-- The Bonami–Beckner operator `Q_t`, the Boolean analogue of the Ornstein–Uhlenbeck semigroup:
`(Q_t f)(x) = ∑_S e^{-t|S|} f̂(S) χ_S(x)`, defined as `booleanSmooth n f t`. Equivalently it
averages `f` over `ρ`-correlated inputs with `ρ = e^{-t}`. -/
noncomputable def bonamiBeckner (t : ℝ) (f : BooleanCube n → ℝ) : BooleanCube n → ℝ :=
  booleanSmooth n f t

/-- Truncation of a real number to the interval `[0, 1]`: `max 0 (min 1 x)`. -/
noncomputable def truncate01 (x : ℝ) : ℝ := max 0 (min 1 x)

/-- The expectation `E[F(X, Y)]` over `ρ`-correlated standard Gaussian vectors `X, Y` in `ℝⁿ`
(coordinate pairs independent, each drawn from `bivariateGaussian ρ`). -/
noncomputable def gaussianExpectation {n : ℕ} (ρ : ℝ) (F : (Fin n → ℝ) → (Fin n → ℝ) → ℝ) : ℝ :=
  let μn := MeasureTheory.Measure.pi (fun _ : Fin n => bivariateGaussian ρ)
  ∫ (xy : Fin n → ℝ × ℝ), F (fun i => (xy i).1) (fun i => (xy i).2) ∂μn

/-- Noise stability of a set at correlation `ρ`; the same as `gaussianNoiseStabilitySet'`. -/
noncomputable def stability {n : ℕ} (A : Set (Fin n → ℝ)) (ρ : ℝ) : ℝ :=
  gaussianNoiseStabilitySet' n A ρ

/-- The quantity `(∑ᵢ E[(∂ᵢ 1_A)²])^{1/2}`, with the partial derivatives taken by `gradient'`
of the indicator `setIndicator' A`.

The indicator restricted to a coordinate line is `{0, 1}`-valued, so its derivative is `0`
wherever it exists, and `fderiv` is `0` where it does not; hence this quantity is `0` for every
set `A`. -/
noncomputable def influenceFactor {n : ℕ} (A : Set (Fin n → ℝ)) : ℝ :=
  Real.sqrt (∑ i : Fin n, (gaussianMean n (fun x => (gradient' (setIndicator' A) x i)^2)))

/-- The probability `Pr[pred ξ]` for `ξ` uniform on the Boolean cube `BooleanCube n`. -/
noncomputable def probability {n : ℕ} (pred : BooleanCube n → Prop) : ℝ :=
  (Finset.filter (fun ξ => pred ξ) Finset.univ).card / (2^n : ℝ)

/-- The probability `Pr[pred X]` for `X` a standard Gaussian vector in `ℝⁿ`. -/
noncomputable def gaussianProbability {n : ℕ} (pred : (Fin n → ℝ) → Prop) : ℝ :=
  let γn := MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
  (γn {x | pred x}).toReal

/-- The Boolean halfspace indicator takes values in `[0, 1]`. -/
lemma booleanHalfspaceIndicator'_bounded (n : ℕ) (a : Fin n → ℝ) (b : ℝ) (ξ : BooleanCube n) :
    0 ≤ booleanHalfspaceIndicator' n a b ξ ∧ booleanHalfspaceIndicator' n a b ξ ≤ 1 := by
  unfold booleanHalfspaceIndicator'
  simp only
  split_ifs <;> norm_num

end Gaussian
