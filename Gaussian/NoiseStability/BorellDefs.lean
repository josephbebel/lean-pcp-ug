import Gaussian.NoiseOp.Basic
import Gaussian.CDF.Quantile
import Gaussian.Bivariate.Defs
import Gaussian.Borell.J.Basic
import Gaussian.NoiseStability.Correlation
import Gaussian.Measure.L1Distance
import Gaussian.Measure.L2Distance
import Gaussian.NoiseStability.Basic
import Gaussian.OU.Basic
import Gaussian.Borell.J.NoiseStability
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.Basic

/-!
# Definitions for Borell's noise-stability theorem

Gaussian objects used in the formalization of Mossel–Neeman, *Robust optimality of Gaussian
noise stability*: Gaussian measure of a set, halfspaces and their indicators, Euclidean norm, the
optimal correlation `1/4 + arcsin(ρ)/(2π)`, the function `v_t = Φ⁻¹ ∘ P_t f`, the coefficient
`k_t = (e^{2t} - 1)^{-1/2}` with its elementary bounds and monotonicity, and the path
`R_t = E_ρ[J(P_t f(X), P_t g(Y))]`. Names without the trailing `'` are abbreviations of the
primed definitions.
-/

open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory

variable {n r : ℕ}


open Classical

/-- `n`-dimensional Gaussian space, the type `Fin n → ℝ`. -/
abbrev GaussianSpace (n : ℕ) := Fin n → ℝ

/-- The standard Gaussian measure `γⁿ(A)` of a set `A ⊆ ℝⁿ`, as a real number. -/
noncomputable def gaussianMeasure' (n : ℕ) (A : Set (Fin n → ℝ)) : ℝ :=
  let γn := MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
  (γn A).toReal


/-- The value `1/4 + arcsin(ρ)/(2π)`. By Sheppard's formula this is `Pr[X ≥ 0, Y ≥ 0]` for
`ρ`-correlated standard Gaussians, the correlation of the halfspace indicator of Gaussian
measure `1/2`; Borell's theorem makes it the optimal value for functions of mean `1/2`. -/
noncomputable def optimalGaussianCorrelation' (ρ : ℝ) : ℝ :=
  1/4 + (1/(2 * Real.pi)) * Real.arcsin ρ

/-- `B ⊆ ℝⁿ` is a halfspace: `B = {x | ⟨a, x⟩ ≥ b}` for some `a ∈ ℝⁿ` and `b ∈ ℝ`. -/
def IsHalfspace' (n : ℕ) (B : Set (Fin n → ℝ)) : Prop :=
  ∃ (a : Fin n → ℝ) (b : ℝ), B = { x | ∑ i, a i * x i ≥ b }

/-- The halfspace indicator `1_{⟨a, x⟩ ≥ b}` on `ℝⁿ`. -/
noncomputable def gaussianHalfspaceIndicator' (n : ℕ) (a : Fin n → ℝ) (b : ℝ) : (Fin n → ℝ) → ℝ :=
  fun x => if ∑ i, a i * x i ≥ b then 1 else 0

/-- `a` has Euclidean norm `1`, stated as `∑ᵢ aᵢ² = 1`. -/
def isNormalized' (n : ℕ) (a : Fin n → ℝ) : Prop :=
  ∑ i, (a i)^2 = 1

/-- The Euclidean norm `(∑ᵢ aᵢ²)^{1/2}` of a vector in `ℝⁿ`. -/
noncomputable def euclideanNorm (n : ℕ) (a : Fin n → ℝ) : ℝ :=
  Real.sqrt (∑ i, (a i)^2)

/-- The expression `δ⁴ (1 - ρ)²`, a placeholder influence threshold for Majority is Stablest.
The robust Majority is Stablest theorem of Mossel–Neeman asserts only that some threshold
`τ > 0` depending on `δ` exists; this definition is not derived from that theorem. -/
noncomputable def τ_threshold_mist' (δ ρ : ℝ) : ℝ :=
  δ^4 * (1 - ρ)^2


/-- The function `v_t = Φ⁻¹ ∘ P_t f` from Mossel–Neeman's proof.

Used in the differentiation argument for Borell's theorem. -/
noncomputable def v_t' (n : ℕ) (t : ℝ) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  stdNormalQuantile (ornsteinUhlenbeck' n t f x)

/-- The function `k_t` from Mossel–Neeman: it captures the curvature term in the derivative
bound.

k_t = (e^{2t} - 1)^{-1/2} for t > 0. -/
noncomputable def k_t' (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else 1 / Real.sqrt (Real.exp (2 * t) - 1)

/-! ### Properties of `k_t`

Elementary positivity facts about `k_t = (e^{2t} - 1)^{-1/2}` and the Ornstein–Uhlenbeck
variance `1 - e^{-2t}`. -/

/-- For `t > 0`, the Ornstein–Uhlenbeck variance `1 - exp(-2t)` is positive. -/
lemma one_sub_exp_neg_two_t_pos (t : ℝ) (ht : 0 < t) : 0 < 1 - Real.exp (-2 * t) := by
  have h1 : -2 * t < 0 := by linarith
  have h2 : Real.exp (-2 * t) < Real.exp 0 := Real.exp_strictMono h1
  simp only [Real.exp_zero] at h2
  linarith

/-- For t > 0, the square root √(1 - exp(-2t)) is positive. -/
lemma sqrt_one_sub_exp_neg_two_t_pos (t : ℝ) (ht : 0 < t) :
    0 < Real.sqrt (1 - Real.exp (-2 * t)) :=
  Real.sqrt_pos.mpr (one_sub_exp_neg_two_t_pos t ht)

/-- For t > 0, the denominator exp(2t) - 1 is positive. -/
lemma exp_two_t_sub_one_pos (t : ℝ) (ht : 0 < t) : 0 < Real.exp (2 * t) - 1 := by
  have h : 1 < Real.exp (2 * t) := by
    -- since 0 < 2t, exp(2t) > exp(0) = 1
    have hpos : 0 < 2 * t := by linarith
    simpa [Real.exp_zero] using (Real.exp_lt_exp.2 hpos)
  linarith

/-- For t > 0, √(exp(2t) - 1) is positive. -/
lemma sqrt_exp_two_t_sub_one_pos (t : ℝ) (ht : 0 < t) :
    0 < Real.sqrt (Real.exp (2 * t) - 1) :=
  Real.sqrt_pos.2 (exp_two_t_sub_one_pos t ht)

/-- For t > 0, we have k_t'(t) > 0. -/
lemma k_t'_pos (t : ℝ) (ht : 0 < t) : 0 < k_t' t := by
  unfold k_t'
  simp only [not_le.mpr ht, ↓reduceIte]
  exact one_div_pos.2 (sqrt_exp_two_t_sub_one_pos t ht)

/-- For t ≥ 0, we have k_t'(t) ≥ 0. -/
lemma k_t'_nonneg (t : ℝ) (ht : 0 ≤ t) : 0 ≤ k_t' t := by
  rcases ht.lt_or_eq with ht_pos | ht_zero
  · exact le_of_lt (k_t'_pos t ht_pos)
  · simp only [← ht_zero, k_t', le_refl, ↓reduceIte]

/-- For t > 0, we have 1 + k_t'(t) > 0. -/
lemma one_add_k_t'_pos (t : ℝ) (ht : 0 < t) : 0 < 1 + k_t' t := by
  have := k_t'_pos t ht
  linarith

/-- For t ≥ 0, we have 1 + k_t'(t) ≥ 1. -/
lemma one_add_k_t'_ge_one (t : ℝ) (ht : 0 ≤ t) : 1 ≤ 1 + k_t' t := by
  have := k_t'_nonneg t ht
  linarith

/-- The square (1 + k_t'(t))² is positive for t > 0. -/
lemma one_add_k_t'_sq_pos (t : ℝ) (ht : 0 < t) : 0 < (1 + k_t' t)^2 :=
  sq_pos_of_pos (one_add_k_t'_pos t ht)

/-- The path `R_t = E_ρ[J(f_t(X), g_t(Y))]` with `f_t = P_t f` and `g_t = P_t g`, from the
proof of Borell's theorem in Mossel–Neeman (the "Proof techniques" subsection of Section 1).

It interpolates between the `J`-noise stability of `f, g` (`t = 0`) and `J` of their means
(`t → ∞`). -/
noncomputable def R_t' (n : ℕ) (t : ℝ) (f g : (Fin n → ℝ) → ℝ) (ρ : ℝ) : ℝ :=
  let f_t := fun x => ornsteinUhlenbeck' n t f x
  let g_t := fun x => ornsteinUhlenbeck' n t g x
  gaussianNoiseStabilityJ' n ρ f_t g_t

/-! ### Abbreviations

Names without the trailing `'`, used in theorem statements. -/

/-- Abbreviation for `gaussianMeasure'`. -/
noncomputable abbrev gaussianMeasure {n : ℕ} := @gaussianMeasure' n


/-- Abbreviation for `k_t'`. -/
noncomputable abbrev k_t := k_t'

/-- For t > 0, we have k_t(t) > 0. -/
lemma k_t_pos (t : ℝ) (ht : 0 < t) : 0 < k_t t := k_t'_pos t ht

/-- For t ≥ 0, we have k_t(t) ≥ 0. -/
lemma k_t_nonneg (t : ℝ) (ht : 0 ≤ t) : 0 ≤ k_t t := k_t'_nonneg t ht

/-- For t > 0, we have 1 + k_t(t) > 0. -/
lemma one_add_k_t_pos (t : ℝ) (ht : 0 < t) : 0 < 1 + k_t t := one_add_k_t'_pos t ht

/-- For t ≥ 0, we have 1 + k_t(t) ≥ 1. -/
lemma one_add_k_t_ge_one (t : ℝ) (ht : 0 ≤ t) : 1 ≤ 1 + k_t t := one_add_k_t'_ge_one t ht

/-- The square (1 + k_t(t))² is positive for t > 0. -/
lemma one_add_k_t_sq_pos (t : ℝ) (ht : 0 < t) : 0 < (1 + k_t t)^2 := one_add_k_t'_sq_pos t ht

/-!
### Numeric bounds for `k_t`

`k_t t ≥ 1` for `0 < t ≤ log 2 / 2` and `k_t t ≤ 1` for `t ≥ log 2 / 2`. These turn a
condition such as `β (k_t t)² ≤ 1/6` into `β ≤ 1/6` when `k_t t ≥ 1`.
-/

lemma exp_two_mul_t_le_two_of_le_log_two_div_two {t : ℝ} (ht : t ≤ Real.log 2 / 2) :
    Real.exp (2 * t) ≤ 2 := by
  have h : 2 * t ≤ Real.log 2 := by nlinarith
  -- `exp` is monotone.
  have hle : Real.exp (2 * t) ≤ Real.exp (Real.log 2) := Real.exp_le_exp.2 h
  have hexp_log : Real.exp (Real.log 2) = (2 : ℝ) := by
    simpa using (Real.exp_log (by norm_num : (0 : ℝ) < 2))
  simpa [hexp_log] using hle

lemma k_t_ge_one_of_pos_of_le_log_two_div_two {t : ℝ} (ht0 : 0 < t) (ht : t ≤ Real.log 2 / 2) :
    1 ≤ k_t t := by
  -- unfold `k_t` for `t > 0`
  have hpos : ¬ t ≤ 0 := by linarith
  simp [k_t, k_t', ite_eq_right hpos]
  have hExp : Real.exp (2 * t) ≤ 2 := exp_two_mul_t_le_two_of_le_log_two_div_two ht
  have hden_pos : 0 < Real.exp (2 * t) - 1 := exp_two_t_sub_one_pos t ht0
  have hden_le : Real.exp (2 * t) - 1 ≤ 1 := by linarith
  have hsqrt_le : Real.sqrt (Real.exp (2 * t) - 1) ≤ 1 := by
    have hsqrt1 : Real.sqrt (1 : ℝ) = 1 := by simp
    have := Real.sqrt_le_sqrt hden_le
    simpa [hsqrt1] using this
  -- `1 ≤ 1/√(exp(2t)-1)` is `√(...) ≤ 1`
  have hsqrt_pos : 0 < Real.sqrt (Real.exp (2 * t) - 1) := Real.sqrt_pos.2 hden_pos
  have hsqrt_ne : Real.sqrt (Real.exp (2 * t) - 1) ≠ 0 := hsqrt_pos.ne'
  -- convert to `1 ≤ 1 / sqrt`
  have : (1 : ℝ) ≤ 1 / Real.sqrt (Real.exp (2 * t) - 1) := by
    -- multiply by the positive denominator
    have := (one_le_div hsqrt_pos).2 hsqrt_le
    simpa [div_eq_mul_inv] using this
  simpa using this

lemma k_t_le_one_of_ge_log_two_div_two {t : ℝ} (ht : Real.log 2 / 2 ≤ t) :
    k_t t ≤ 1 := by
  by_cases ht0 : t ≤ 0
  · -- `k_t t = 0` when `t ≤ 0`.
    simp [k_t, k_t', ht0]
  · have htpos : 0 < t := lt_of_not_ge ht0
    -- unfold `k_t` for `t > 0`
    have hpos : ¬ t ≤ 0 := not_le.mpr htpos
    simp [k_t, k_t', ite_eq_right hpos]
    -- show `sqrt(exp(2t)-1) ≥ 1`
    have hexp : (2 : ℝ) ≤ Real.exp (2 * t) := by
      have : Real.exp (Real.log 2) ≤ Real.exp (2 * t) := by
        refine Real.exp_le_exp.2 ?_
        nlinarith [ht]
      simpa [Real.exp_log (by norm_num : (0 : ℝ) < 2)] using this
    have hden_ge : (1 : ℝ) ≤ Real.exp (2 * t) - 1 := by linarith
    have hden_pos : 0 < Real.exp (2 * t) - 1 := lt_of_lt_of_le (by norm_num) hden_ge
    have hsqrt_ge : (1 : ℝ) ≤ Real.sqrt (Real.exp (2 * t) - 1) := by
      have h' : Real.sqrt (1 : ℝ) ≤ Real.sqrt (Real.exp (2 * t) - 1) :=
        Real.sqrt_le_sqrt hden_ge
      simpa using h'
    -- `1 / sqrt(…) ≤ 1` follows from `1 ≤ sqrt(…)`.
    have hsqrt_pos : 0 < Real.sqrt (Real.exp (2 * t) - 1) := Real.sqrt_pos.2 hden_pos
    have : (1 / Real.sqrt (Real.exp (2 * t) - 1) : ℝ) ≤ 1 := by
      -- multiply by positive denominator
      have := (div_le_one hsqrt_pos).2 hsqrt_ge
      simpa using this
    simpa using this

/-! ### Monotonicity of `k_t` on positive times -/

lemma k_t_antitoneOn_Ioi : AntitoneOn k_t (Set.Ioi (0 : ℝ)) := by
  intro t ht s hs hts
  have ht0 : 0 < t := ht
  have hs0 : 0 < s := hs
  have hkt : k_t t = 1 / Real.sqrt (Real.exp (2 * t) - 1) := by
    have : ¬ t ≤ 0 := not_le.mpr ht0
    simp [k_t, k_t', this]
  have hks : k_t s = 1 / Real.sqrt (Real.exp (2 * s) - 1) := by
    have : ¬ s ≤ 0 := not_le.mpr hs0
    simp [k_t, k_t', this]
  -- `exp` is monotone, so `exp(2t)-1 ≤ exp(2s)-1` when `t ≤ s`.
  have h_exp : Real.exp (2 * t) ≤ Real.exp (2 * s) := by
    refine Real.exp_le_exp.2 ?_
    nlinarith
  have h_sub : Real.exp (2 * t) - 1 ≤ Real.exp (2 * s) - 1 := by linarith
  have h_sqrt : Real.sqrt (Real.exp (2 * t) - 1) ≤ Real.sqrt (Real.exp (2 * s) - 1) :=
    Real.sqrt_le_sqrt h_sub
  have h_sqrt_pos : 0 < Real.sqrt (Real.exp (2 * t) - 1) :=
    sqrt_exp_two_t_sub_one_pos t ht0
  have h_one_div :
      1 / Real.sqrt (Real.exp (2 * s) - 1) ≤ 1 / Real.sqrt (Real.exp (2 * t) - 1) := by
    -- `x ↦ 1/x` is antitone on `(0,∞)`.
    simpa [one_div] using one_div_le_one_div_of_le h_sqrt_pos h_sqrt
  simpa [hkt, hks] using h_one_div

lemma k_t_sq_antitoneOn_Ioi : AntitoneOn (fun t => (k_t t) ^ 2) (Set.Ioi (0 : ℝ)) := by
  intro t ht s hs hts
  have hk : k_t s ≤ k_t t := k_t_antitoneOn_Ioi ht hs hts
  have hkt0 : 0 ≤ k_t t := (k_t_pos t ht).le
  have hks0 : 0 ≤ k_t s := (k_t_pos s hs).le
  -- Squaring preserves order on nonnegative reals.
  have : (k_t s) ^ 2 ≤ (k_t t) ^ 2 := by
    simpa [pow_two] using mul_le_mul hk hk hks0 hkt0
  exact this

lemma six_mul_beta_mul_k_t_sq_le_one_of_le
    {β t s : ℝ} (hβ0 : 0 ≤ β)
    (ht : t ∈ Set.Ioi (0 : ℝ)) (hs : s ∈ Set.Ioi (0 : ℝ)) (hts : t ≤ s)
    (hβt : 6 * β * (k_t t) ^ 2 ≤ 1) :
    6 * β * (k_t s) ^ 2 ≤ 1 := by
  have hsq : (k_t s) ^ 2 ≤ (k_t t) ^ 2 := k_t_sq_antitoneOn_Ioi ht hs hts
  have hc0 : 0 ≤ (6 * β : ℝ) := mul_nonneg (by norm_num : (0 : ℝ) ≤ 6) hβ0
  have hmul : (6 * β) * (k_t s) ^ 2 ≤ (6 * β) * (k_t t) ^ 2 :=
    mul_le_mul_of_nonneg_left hsq hc0
  have hmul' : 6 * β * (k_t s) ^ 2 ≤ 6 * β * (k_t t) ^ 2 := by
    simpa [mul_assoc, mul_left_comm, mul_comm] using hmul
  exact le_trans hmul' hβt

/-- Abbreviation for `R_t'`. -/
noncomputable abbrev R_t {n : ℕ} := @R_t' n

/-- Abbreviation for `v_t'`. -/
noncomputable abbrev v_t {n : ℕ} := @v_t' n

/-- Abbreviation for `IsHalfspace'`. -/
abbrev IsHalfspace {n : ℕ} := @IsHalfspace' n



/-- Abbreviation for `euclideanNorm`. -/
noncomputable abbrev euclideanL2Norm {n : ℕ} := @euclideanNorm n

/-- Abbreviation for `setIndicator'`; the name distinguishes it from the slice indicator. -/
noncomputable abbrev gaussianIndicator {n : ℕ} := @setIndicator' n


/-- Abbreviation for `gaussianCorrelation'`. -/
noncomputable abbrev gaussianCorrelation {n : ℕ} := @gaussianCorrelation' n

/-- Abbreviation for `optimalGaussianCorrelation'`. -/
noncomputable abbrev optimalGaussianCorrelation := optimalGaussianCorrelation'

/-- Abbreviation for `gaussianL1Distance'`. -/
noncomputable abbrev gaussianL1Distance {n : ℕ} := @gaussianL1Distance' n

/-- Abbreviation for `gaussianL2Distance'`. -/
noncomputable abbrev gaussianL2Distance {n : ℕ} := @gaussianL2Distance' n

/-- Abbreviation for `isNormalized'`. -/
abbrev isNormalized {n : ℕ} := @isNormalized' n

end Gaussian
