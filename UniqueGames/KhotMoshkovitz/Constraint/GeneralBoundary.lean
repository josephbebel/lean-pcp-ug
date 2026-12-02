import UniqueGames.KhotMoshkovitz.Tests

/-!
# The general low boundary test on a subset of the coordinates (§5)

Reference: Khot–Moshkovitz, *Candidate Hard Unique Game*, §5.

> **General Low Boundary Test with Parameter `α` on Subset `K ⊆ {1,…,n}`**
> * Pick `x, w ∈ 𝒩ⁿ` independently.  Let `y_K̄ = x_K̄` and `y_K = (1−α)x_K + √(2α−α²) w_K`.
> * Reject if and only if `f(x) ≠ f(y)`.
>
> **Lemma 5.2.**  If `f` is an encoding of a boolean assignment `σ` as in equation (8), then `f`
> rejects the general low boundary test on subset `K` with probability `O(√(α|K|))`.

For `K = univ` this is the §4 low boundary test (`generalLowBoundaryRejectProb_univ` below), and
the bound specialises to Lemma 4.1's `O(√(αn))`.

## The proof

As in §4 the real code depends on `x` only through linear forms, but here two linear forms of
the same `x` occur, so the test does *not* collapse to a one-dimensional double integral: writing
`L a x = ∑ᵢ a(i) xᵢ`, `P = L (σ·1_K)` and `S = L σ`,

`⟨σ, y⟩ = S x − α · P x + √(2α−α²) · P w`.

The estimate nevertheless only ever uses *marginal* laws, because the union bound

`disagreement ⟹ |P x| ≥ R  or  distInt (S x) ≤ αR + √(2α−α²)|P w|`

splits into an event depending on `x` through `P` alone and an event depending on `x` through `S`
alone (the second variable `w` lives in the other factor of the product measure, so Fubini
separates it).  The two marginal laws `N(0,|K|)` and `N(0,n)` are supplied by
`UniqueGames.KhotMoshkovitz.integral_linearForm`, and the analytic inputs are the same two facts
used in §4: Markov's inequality (`gaussianReal_abs_ge_measure_le`) and the lattice estimate
(`gaussianReal_distInt_le_measure_le`).
-/

open MeasureTheory ProbabilityTheory

namespace UniqueGames.KhotMoshkovitz
open Gaussian

noncomputable section

variable {n : ℕ}

/-! ## The test -/

/-- The noise coefficient `√(2α − α²) = √(1 − (1−α)²)` of an `α`-perturbation. -/
def noiseCoeff (α : ℝ) : ℝ := Real.sqrt (1 - (1 - α) ^ 2)

theorem noiseCoeff_nonneg (α : ℝ) : 0 ≤ noiseCoeff α := Real.sqrt_nonneg _

theorem noiseCoeff_le_sqrt (α : ℝ) : noiseCoeff α ≤ 1.5 * Real.sqrt α := by
  have h := noise_coeff_le α
  have h2 := sqrt_two_le
  have hs : 0 ≤ Real.sqrt α := Real.sqrt_nonneg _
  calc noiseCoeff α ≤ Real.sqrt 2 * Real.sqrt α := h
    _ ≤ 1.5 * Real.sqrt α := by nlinarith

/-- `σ` restricted to `K`, extended by zero: the coefficient vector of the linear form
`x ↦ ∑_{i ∈ K} σ(i) xᵢ`. -/
def restrictOn (K : Finset (Fin n)) (σ : Fin n → ℝ) : Fin n → ℝ :=
  fun i => if i ∈ K then σ i else 0

/-- The perturbed point `y` of the general low boundary test: `y` agrees with `x` off `K` and is
an `α`-perturbation of `x` on `K`. -/
def subsetPerturb (K : Finset (Fin n)) (α : ℝ) (x w : Fin n → ℝ) : Fin n → ℝ :=
  fun i => if i ∈ K then (1 - α) * x i + noiseCoeff α * w i else x i

/-- The general low boundary test with parameter `α` on the subset `K` (§5).

`x, w` are independent standard Gaussians, `y = subsetPerturb K α x w`, and the test rejects iff
`f x ≠ f y`; for a `±1`-valued `f` that probability is `(1 − E[f(x) f(y)])/2`. -/
def generalLowBoundaryRejectProb (n : ℕ) (K : Finset (Fin n)) (α : ℝ) (f : (Fin n → ℝ) → ℝ) : ℝ :=
  (1 - ∫ xw : (Fin n → ℝ) × (Fin n → ℝ), f xw.1 * f (subsetPerturb K α xw.1 xw.2)
        ∂((stdGaussianPi n).prod (stdGaussianPi n))) / 2

/-! ### Sanity checks on the definition -/

theorem subsetPerturb_empty (α : ℝ) (x w : Fin n → ℝ) : subsetPerturb ∅ α x w = x := by
  funext i; simp [subsetPerturb]

theorem subsetPerturb_univ (α : ℝ) (x w : Fin n → ℝ) :
    subsetPerturb Finset.univ α x w = fun i => (1 - α) * x i + noiseCoeff α * w i := by
  funext i; simp [subsetPerturb]

/-- On the empty subset the test never rejects (`y = x`). -/
theorem generalLowBoundaryRejectProb_empty (α : ℝ) (σ : Fin n → ℝ) :
    generalLowBoundaryRejectProb n ∅ α (realCode σ) = 0 := by
  unfold generalLowBoundaryRejectProb
  simp only [subsetPerturb_empty]
  have : ∀ xw : (Fin n → ℝ) × (Fin n → ℝ), realCode σ xw.1 * realCode σ xw.1 = 1 :=
    fun xw => realCode_sq σ xw.1
  simp [this]

/-- The `ρ`-correlated stability as an integral against the product of two standard Gaussians. -/
theorem gaussianNoiseStability_eq_prod_integral (n : ℕ) (ρ : ℝ) (f : (Fin n → ℝ) → ℝ)
    (hf : Measurable f) :
    gaussianNoiseStability n ρ f
      = ∫ uv : (Fin n → ℝ) × (Fin n → ℝ),
          f uv.1 * f (fun i => ρ * uv.1 i + Real.sqrt (1 - ρ ^ 2) * uv.2 i)
          ∂((stdGaussianPi n).prod (stdGaussianPi n)) := by
  have hΦ : Measurable (fun uv : (Fin n → ℝ) × (Fin n → ℝ) =>
      fun i => (uv.1 i, ρ * uv.1 i + Real.sqrt (1 - ρ ^ 2) * uv.2 i)) := by
    refine Measurable.of_eval (fun i => ?_)
    have h1 : Measurable (fun uv : (Fin n → ℝ) × (Fin n → ℝ) => uv.1 i) :=
      (measurable_pi_apply i).comp measurable_fst
    have h2 : Measurable (fun uv : (Fin n → ℝ) × (Fin n → ℝ) => uv.2 i) :=
      (measurable_pi_apply i).comp measurable_snd
    exact h1.prodMk ((h1.const_mul ρ).add (h2.const_mul (Real.sqrt (1 - ρ ^ 2))))
  have hInt : Measurable (fun xy : Fin n → ℝ × ℝ =>
      f (fun i => (xy i).1) * f (fun i => (xy i).2)) := by
    refine (hf.comp (Measurable.of_eval (fun i => ?_))).mul
      (hf.comp (Measurable.of_eval (fun i => ?_)))
    · exact measurable_fst.comp (measurable_pi_apply i)
    · exact measurable_snd.comp (measurable_pi_apply i)
  unfold gaussianNoiseStability
  show ∫ (xy : Fin n → ℝ × ℝ), f (fun i => (xy i).1) * f (fun i => (xy i).2)
      ∂(coupledPi n ρ) = _
  rw [coupledPi_eq_map n ρ, integral_map hΦ.aemeasurable hInt.aestronglyMeasurable]

/-- On `K = univ` the general test is the §4 low boundary test. -/
theorem generalLowBoundaryRejectProb_univ (n : ℕ) (α : ℝ) (f : (Fin n → ℝ) → ℝ)
    (hf : Measurable f) :
    generalLowBoundaryRejectProb n Finset.univ α f = lowBoundaryRejectProb n α f := by
  unfold generalLowBoundaryRejectProb lowBoundaryRejectProb correlatedRejectProb
  rw [gaussianNoiseStability_eq_prod_integral n (1 - α) f hf]
  congr 2
  refine integral_congr_ae (Filter.Eventually.of_forall (fun uv => ?_))
  simp only [subsetPerturb_univ, noiseCoeff]

/-! ## The three linear forms -/

/-- Rewriting the perturbed linear form: `⟨σ, y⟩ = ⟨σ,x⟩ − α⟨σ·1_K, x⟩ + √(2α−α²)⟨σ·1_K, w⟩`. -/
theorem linearForm_subsetPerturb (K : Finset (Fin n)) (α : ℝ) (σ x w : Fin n → ℝ) :
    (∑ i, σ i * subsetPerturb K α x w i)
      = (∑ i, σ i * x i) - α * (∑ i, restrictOn K σ i * x i)
        + noiseCoeff α * (∑ i, restrictOn K σ i * w i) := by
  have hpt : ∀ i : Fin n, σ i * subsetPerturb K α x w i
      = σ i * x i - α * (restrictOn K σ i * x i)
        + noiseCoeff α * (restrictOn K σ i * w i) := by
    intro i
    by_cases h : i ∈ K
    · simp only [subsetPerturb, restrictOn, ite_eq_left h]; ring
    · simp only [subsetPerturb, restrictOn, ite_eq_right h]; ring
  rw [Finset.sum_congr rfl (fun i _ => hpt i), Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum]

/-- For a `±1` assignment the restricted linear form has variance exactly `|K|`. -/
theorem linearFormVar_restrictOn (K : Finset (Fin n)) (σ : Fin n → ℝ)
    (hσ : ∀ i, σ i = 1 ∨ σ i = -1) : linearFormVar (restrictOn K σ) = (K.card : NNReal) := by
  apply NNReal.eq
  have hpt : ∀ i : Fin n, (restrictOn K σ i) ^ 2 = if i ∈ K then (1 : ℝ) else 0 := by
    intro i
    by_cases h : i ∈ K
    · simp only [restrictOn, ite_eq_left h]
      rcases hσ i with h1 | h1 <;> rw [h1] <;> norm_num
    · simp [restrictOn, h]
  show (∑ i, (restrictOn K σ i) ^ 2) = ((K.card : NNReal) : ℝ)
  rw [Finset.sum_congr rfl (fun i _ => hpt i)]
  simp

/-! ## The abstract two-factor estimate

Everything below is stated for three coefficient vectors `a` (the "spread" form, of variance at
least `1`), `b` (the drift form, read off the first factor) and `d` (the noise form, read off the
second factor). -/

/-- The disagreement indicator of a two-query test whose second query is
`⟨a,x⟩ − α⟨b,x⟩ + c⟨d,w⟩`. -/
def prodDisagree (a b d : Fin n → ℝ) (α c : ℝ) (xw : (Fin n → ℝ) × (Fin n → ℝ)) : ℝ :=
  (1 - interval (∑ i, a i * xw.1 i) *
      interval ((∑ i, a i * xw.1 i) - α * (∑ i, b i * xw.1 i) + c * (∑ i, d i * xw.2 i))) / 2

theorem measurable_fstLinear (a : Fin n → ℝ) :
    Measurable (fun xw : (Fin n → ℝ) × (Fin n → ℝ) => ∑ i, a i * xw.1 i) :=
  (measurable_linearForm a).comp measurable_fst

theorem measurable_sndLinear (d : Fin n → ℝ) :
    Measurable (fun xw : (Fin n → ℝ) × (Fin n → ℝ) => ∑ i, d i * xw.2 i) :=
  (measurable_linearForm d).comp measurable_snd

theorem measurable_prodDisagree (a b d : Fin n → ℝ) (α c : ℝ) :
    Measurable (prodDisagree a b d α c) := by
  unfold prodDisagree
  exact (measurable_const.sub ((measurable_interval.comp (measurable_fstLinear a)).mul
    (measurable_interval.comp
      (((measurable_fstLinear a).sub ((measurable_fstLinear b).const_mul α)).add
        ((measurable_sndLinear d).const_mul c))))).div_const 2

theorem prodDisagree_nonneg (a b d : Fin n → ℝ) (α c : ℝ) (xw) :
    0 ≤ prodDisagree a b d α c xw :=
  one_sub_interval_mul_interval_nonneg _ _

theorem prodDisagree_le_one (a b d : Fin n → ℝ) (α c : ℝ) (xw) :
    prodDisagree a b d α c xw ≤ 1 :=
  one_sub_interval_mul_interval_le_one _ _

theorem integrable_prodDisagree (a b d : Fin n → ℝ) (α c : ℝ) :
    Integrable (prodDisagree a b d α c) ((stdGaussianPi n).prod (stdGaussianPi n)) := by
  refine Integrable.mono' (integrable_const (1 : ℝ))
    (measurable_prodDisagree a b d α c).aestronglyMeasurable
    (Filter.Eventually.of_forall (fun xw => ?_))
  rw [Real.norm_eq_abs, abs_of_nonneg (prodDisagree_nonneg a b d α c xw)]
  exact prodDisagree_le_one a b d α c xw

/-- Pointwise catching of a disagreement, in the shape `s' = s − α p + c v`. -/
theorem disagree_le_indicators_gen {α c R s p v : ℝ} (hα : 0 ≤ α) (hc : 0 ≤ c) :
    (1 - interval s * interval (s - α * p + c * v)) / 2
      ≤ (if R ≤ |p| then (1 : ℝ) else 0)
        + (if distInt s ≤ α * R + c * |v| then (1 : ℝ) else 0) := by
  by_cases hdis : interval s = interval (s - α * p + c * v)
  · rw [one_sub_interval_mul_interval_eq_zero hdis]
    positivity
  · have hd : distInt s ≤ |(s - α * p + c * v) - s| := interval_ne_imp_distInt_le hdis
    have hsplit : |(s - α * p + c * v) - s| ≤ α * |p| + c * |v| := by
      have hrw : (s - α * p + c * v) - s = c * v - α * p := by ring
      rw [hrw]
      calc |c * v - α * p| ≤ |c * v| + |α * p| := abs_sub _ _
        _ = c * |v| + α * |p| := by
            rw [abs_mul, abs_mul, abs_of_nonneg hc, abs_of_nonneg hα]
        _ = α * |p| + c * |v| := by ring
    rcases le_total |p| R with hle | hle
    · have hbound : distInt s ≤ α * R + c * |v| := by
        have : α * |p| ≤ α * R := mul_le_mul_of_nonneg_left hle hα
        linarith
      rw [ite_eq_left hbound]
      have h1 : (0 : ℝ) ≤ if R ≤ |p| then (1 : ℝ) else 0 := by
        by_cases h : R ≤ |p| <;> simp [h]
      have := one_sub_interval_mul_interval_le_one s (s - α * p + c * v)
      linarith
    · rw [ite_eq_left hle]
      have h2 : (0 : ℝ) ≤ if distInt s ≤ α * R + c * |v| then (1 : ℝ) else 0 := by
        by_cases h : distInt s ≤ α * R + c * |v| <;> simp [h]
      have := one_sub_interval_mul_interval_le_one s (s - α * p + c * v)
      linarith

/-! ### The two indicator integrals -/

theorem measurable_indicatorFst (b : Fin n → ℝ) (R : ℝ) :
    Measurable (fun xw : (Fin n → ℝ) × (Fin n → ℝ) =>
      if R ≤ |∑ i, b i * xw.1 i| then (1 : ℝ) else 0) :=
  Measurable.ite (measurableSet_abs_ge R |>.preimage (measurable_fstLinear b))
    measurable_const measurable_const

theorem measurable_indicatorSnd (a d : Fin n → ℝ) (α c R : ℝ) :
    Measurable (fun xw : (Fin n → ℝ) × (Fin n → ℝ) =>
      if distInt (∑ i, a i * xw.1 i) ≤ α * R + c * |∑ i, d i * xw.2 i| then (1 : ℝ) else 0) := by
  refine Measurable.ite ?_ measurable_const measurable_const
  have hnorm : Measurable (fun xw : (Fin n → ℝ) × (Fin n → ℝ) =>
      |∑ i, d i * xw.2 i|) := by
    simpa only [Function.comp_def, Real.norm_eq_abs] using
      (measurable_norm.comp (measurable_sndLinear d))
  exact measurableSet_le (measurable_distInt.comp (measurable_fstLinear a))
    (measurable_const.add (hnorm.const_mul c))

theorem integrable_of_measurable_bounded {μ : Measure ((Fin n → ℝ) × (Fin n → ℝ))}
    [IsProbabilityMeasure μ] {g : (Fin n → ℝ) × (Fin n → ℝ) → ℝ} (hg : Measurable g)
    (hb : ∀ z, |g z| ≤ 1) : Integrable g μ := by
  refine Integrable.mono' (integrable_const (1 : ℝ)) hg.aestronglyMeasurable
    (Filter.Eventually.of_forall (fun z => ?_))
  rw [Real.norm_eq_abs]
  exact hb z

theorem abs_ite_one_le (P : Prop) [Decidable P] : |if P then (1 : ℝ) else 0| ≤ 1 := by
  by_cases h : P <;> simp [h]

attribute [local irreducible] linearFormVar distInt

/-- The first truncation event has the tail mass of the one-dimensional Gaussian linear form. -/
theorem integral_indicatorFst_eq_measure (b : Fin n → ℝ) (R : ℝ) :
    ∫ xw, (if R ≤ |∑ i, b i * xw.1 i| then (1 : ℝ) else 0)
        ∂((stdGaussianPi n).prod (stdGaussianPi n))
      = (gaussianReal 0 (linearFormVar b)).real {s : ℝ | R ≤ |s|} := by
  have hmeas1 : Measurable (fun s : ℝ => if R ≤ |s| then (1 : ℝ) else 0) :=
    Measurable.ite (measurableSet_abs_ge R) measurable_const measurable_const
  calc ∫ xw, (if R ≤ |∑ i, b i * xw.1 i| then (1 : ℝ) else 0)
        ∂((stdGaussianPi n).prod (stdGaussianPi n))
      = ∫ x, (if R ≤ |∑ i, b i * x i| then (1 : ℝ) else 0) ∂(stdGaussianPi n) := by
        have h := integral_fun_fst (μ := stdGaussianPi n) (ν := stdGaussianPi n)
          (fun x => if R ≤ |∑ i, b i * x i| then (1 : ℝ) else 0)
        simpa only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul] using h
    _ = ∫ s, (if R ≤ |s| then (1 : ℝ) else 0) ∂(gaussianReal 0 (linearFormVar b)) :=
        integral_linearForm b (g := fun s => if R ≤ |s| then (1 : ℝ) else 0) hmeas1
    _ = (gaussianReal 0 (linearFormVar b)).real {s : ℝ | R ≤ |s|} :=
        integral_ite_one _ (measurableSet_abs_ge R)

/-- The first indicator integral: `Pr[|⟨b,x⟩| ≥ R] ≤ √(‖b‖²)/R`. -/
theorem integral_indicatorFst_le (b : Fin n → ℝ) {R : ℝ} (hR : 0 < R) :
    ∫ xw, (if R ≤ |∑ i, b i * xw.1 i| then (1 : ℝ) else 0)
        ∂((stdGaussianPi n).prod (stdGaussianPi n))
      ≤ Real.sqrt (linearFormVar b) / R := by
  have hmass := integral_indicatorFst_eq_measure b R
  exact hmass.le.trans (gaussianReal_abs_ge_measure_le (linearFormVar b) hR)

/-- The second indicator integral: `Pr[distInt ⟨a,x⟩ ≤ αR + c|⟨d,w⟩|] ≤ 9αR + 9c√(‖d‖²)`. -/
theorem integral_indicatorSnd_le (a d : Fin n → ℝ) {α c R : ℝ}
    (hva : 1 ≤ ((linearFormVar a : NNReal) : ℝ)) (hα : 0 ≤ α) (hc : 0 ≤ c) (hR : 0 ≤ R) :
    ∫ xw, (if distInt (∑ i, a i * xw.1 i) ≤ α * R + c * |∑ i, d i * xw.2 i| then (1 : ℝ) else 0)
        ∂((stdGaussianPi n).prod (stdGaussianPi n))
      ≤ 9 * (α * R) + 9 * c * Real.sqrt (linearFormVar d) := by
  classical
  set F : (Fin n → ℝ) × (Fin n → ℝ) → ℝ := fun xw =>
    if distInt (∑ i, a i * xw.1 i) ≤ α * R + c * |∑ i, d i * xw.2 i| then (1 : ℝ) else 0 with hF
  have hFmeas : Measurable F := measurable_indicatorSnd a d α c R
  have hint : Integrable F ((stdGaussianPi n).prod (stdGaussianPi n)) :=
    integrable_of_measurable_bounded hFmeas (fun z => abs_ite_one_le _)
  -- Fubini with the `w`-integral outermost
  rw [integral_prod_symm _ hint]
  -- the inner `x`-integral is a one-dimensional lattice measure
  have hinner : ∀ w : Fin n → ℝ,
      (∫ x, F (x, w) ∂(stdGaussianPi n)) ≤ 9 * (α * R + c * |∑ i, d i * w i|) := by
    intro w
    let radius := α * R + c * |∑ i, d i * w i|
    have hr0 : 0 ≤ radius := add_nonneg (mul_nonneg hα hR) (mul_nonneg hc (abs_nonneg _))
    let indicator (s : ℝ) : ℝ := if distInt s ≤ radius then 1 else 0
    have hmeas1 : Measurable indicator :=
      Measurable.ite (measurableSet_distInt_le radius) measurable_const measurable_const
    have h1 := integral_linearForm a (g := indicator) hmeas1
    change (∫ x, indicator (∑ i, a i * x i) ∂(stdGaussianPi n)) ≤ 9 * radius
    rw [h1, integral_ite_one _ (measurableSet_distInt_le _)]
    exact gaussianReal_distInt_le_measure_le (linearFormVar a) hva hr0
  have houtInt := hint.integral_prod_right
  -- the `w`-integral of `|⟨d,w⟩|`
  have habs : Integrable (fun w : Fin n → ℝ => |∑ i, d i * w i|) (stdGaussianPi n) := by
    have h1 : Integrable (fun s : ℝ => |s|)
        ((stdGaussianPi n).map (fun w : Fin n → ℝ => ∑ i, d i * w i)) := by
      rw [map_linearForm d]
      exact integrable_abs_gaussianReal _
    exact (integrable_map_measure continuous_abs.measurable.aestronglyMeasurable
      (measurable_linearForm d).aemeasurable).mp h1
  have hbound : Integrable (fun w : Fin n → ℝ => 9 * (α * R + c * |∑ i, d i * w i|))
      (stdGaussianPi n) := ((integrable_const (α * R)).add (habs.const_mul c)).const_mul 9
  have habsval : ∫ w, |∑ i, d i * w i| ∂(stdGaussianPi n) ≤ Real.sqrt (linearFormVar d) := by
    rw [integral_linearForm d (g := fun s : ℝ => |s|) continuous_abs.measurable]
    exact integral_abs_gaussianReal_le _
  calc ∫ w, (∫ x, F (x, w) ∂(stdGaussianPi n)) ∂(stdGaussianPi n)
      ≤ ∫ w, 9 * (α * R + c * |∑ i, d i * w i|) ∂(stdGaussianPi n) :=
        integral_mono houtInt hbound hinner
    _ = 9 * (α * R) + 9 * c * ∫ w, |∑ i, d i * w i| ∂(stdGaussianPi n) := by
        have hrw : (fun w : Fin n → ℝ => 9 * (α * R + c * |∑ i, d i * w i|))
            = fun w : Fin n → ℝ => 9 * (α * R) + (9 * c) * |∑ i, d i * w i| := by
          funext w; ring
        rw [hrw, integral_add (integrable_const _) (habs.const_mul (9 * c)),
          integral_const_mul, integral_const]
        simp [integral_const_mul]
    _ ≤ 9 * (α * R) + 9 * c * Real.sqrt (linearFormVar d) := by
        have h9c : 0 ≤ 9 * c := by linarith
        nlinarith [habsval, h9c]

/-- The abstract two-factor estimate.  The rejection probability of a test whose second query
has linear form `⟨a,x⟩ − α⟨b,x⟩ + c⟨d,w⟩` is at most `√(‖b‖²)/R + 9αR + 9c√(‖d‖²)`, for every
truncation level `R > 0`, provided the *spread* form `⟨a,x⟩` has variance at least `1`. -/
theorem integral_prodDisagree_le (a b d : Fin n → ℝ) {α c R : ℝ}
    (hva : 1 ≤ ((linearFormVar a : NNReal) : ℝ)) (hα : 0 ≤ α) (hc : 0 ≤ c) (hR : 0 < R) :
    ∫ xw, prodDisagree a b d α c xw ∂((stdGaussianPi n).prod (stdGaussianPi n))
      ≤ Real.sqrt (linearFormVar b) / R + 9 * (α * R)
        + 9 * c * Real.sqrt (linearFormVar d) := by
  have hind1 : Integrable (fun xw : (Fin n → ℝ) × (Fin n → ℝ) =>
      if R ≤ |∑ i, b i * xw.1 i| then (1 : ℝ) else 0)
      ((stdGaussianPi n).prod (stdGaussianPi n)) :=
    integrable_of_measurable_bounded (measurable_indicatorFst b R) (fun z => abs_ite_one_le _)
  have hind2 : Integrable (fun xw : (Fin n → ℝ) × (Fin n → ℝ) =>
      if distInt (∑ i, a i * xw.1 i) ≤ α * R + c * |∑ i, d i * xw.2 i| then (1 : ℝ) else 0)
      ((stdGaussianPi n).prod (stdGaussianPi n)) :=
    integrable_of_measurable_bounded (measurable_indicatorSnd a d α c R) (fun z => abs_ite_one_le _)
  have hmono : ∫ xw, prodDisagree a b d α c xw ∂((stdGaussianPi n).prod (stdGaussianPi n))
      ≤ ∫ xw, ((if R ≤ |∑ i, b i * xw.1 i| then (1 : ℝ) else 0)
          + (if distInt (∑ i, a i * xw.1 i) ≤ α * R + c * |∑ i, d i * xw.2 i| then (1 : ℝ) else 0))
        ∂((stdGaussianPi n).prod (stdGaussianPi n)) := by
    refine integral_mono (integrable_prodDisagree a b d α c) (hind1.add hind2) (fun xw => ?_)
    exact disagree_le_indicators_gen hα hc
  refine hmono.trans ?_
  rw [integral_add hind1 hind2]
  have h1 := integral_indicatorFst_le b hR
  have h2 := integral_indicatorSnd_le a d hva hα hc hR.le
  linarith

/-! ## Lemma 5.2 -/

/-- The general low boundary test on the real code, in the `prodDisagree` normal form. -/
theorem generalLowBoundaryRejectProb_realCode (n : ℕ) (K : Finset (Fin n)) (α : ℝ)
    (σ : Fin n → ℝ) :
    generalLowBoundaryRejectProb n K α (realCode σ)
      = ∫ xw, prodDisagree σ (restrictOn K σ) (restrictOn K σ) α (noiseCoeff α) xw
          ∂((stdGaussianPi n).prod (stdGaussianPi n)) := by
  have hrw : ∀ xw : (Fin n → ℝ) × (Fin n → ℝ),
      realCode σ xw.1 * realCode σ (subsetPerturb K α xw.1 xw.2)
        = interval (∑ i, σ i * xw.1 i) *
            interval ((∑ i, σ i * xw.1 i) - α * (∑ i, restrictOn K σ i * xw.1 i)
              + noiseCoeff α * (∑ i, restrictOn K σ i * xw.2 i)) := by
    intro xw
    unfold realCode
    rw [linearForm_subsetPerturb K α σ xw.1 xw.2]
  unfold generalLowBoundaryRejectProb
  simp only [hrw]
  set μ := (stdGaussianPi n).prod (stdGaussianPi n) with hμ
  have hInt : Integrable (fun xw : (Fin n → ℝ) × (Fin n → ℝ) =>
      interval (∑ i, σ i * xw.1 i) *
        interval ((∑ i, σ i * xw.1 i) - α * (∑ i, restrictOn K σ i * xw.1 i)
          + noiseCoeff α * (∑ i, restrictOn K σ i * xw.2 i))) μ := by
    refine Integrable.mono' (integrable_const (1 : ℝ)) ?_
      (Filter.Eventually.of_forall (fun xw => ?_))
    · exact ((measurable_interval.comp (measurable_fstLinear σ)).mul
        (measurable_interval.comp
          (((measurable_fstLinear σ).sub
            ((measurable_fstLinear (restrictOn K σ)).const_mul α)).add
            ((measurable_sndLinear (restrictOn K σ)).const_mul (noiseCoeff α))))).aestronglyMeasurable
    · rw [Real.norm_eq_abs]
      exact abs_interval_mul_interval_le_one _ _
  unfold prodDisagree
  rw [show (fun xw : (Fin n → ℝ) × (Fin n → ℝ) =>
      (1 - interval (∑ i, σ i * xw.1 i) *
        interval ((∑ i, σ i * xw.1 i) - α * (∑ i, restrictOn K σ i * xw.1 i)
          + noiseCoeff α * (∑ i, restrictOn K σ i * xw.2 i))) / 2)
      = fun xw => (1 - interval (∑ i, σ i * xw.1 i) *
        interval ((∑ i, σ i * xw.1 i) - α * (∑ i, restrictOn K σ i * xw.1 i)
          + noiseCoeff α * (∑ i, restrictOn K σ i * xw.2 i))) / 2 from rfl]
  rw [integral_div, integral_sub (integrable_const (1 : ℝ)) hInt]
  simp

/-- The arithmetic step of Lemma 5.2: with `R = √m/√α` the bound of `integral_prodDisagree_le`
is at most `24 √(α m)`. -/
theorem lemma_5_2_numeric {m α : ℝ} (hm : 1 ≤ m) (hα : 0 < α) :
    Real.sqrt m / (Real.sqrt m / Real.sqrt α) + 9 * (α * (Real.sqrt m / Real.sqrt α))
        + 9 * (1.5 * Real.sqrt α) * Real.sqrt m
      ≤ 24 * (Real.sqrt α * Real.sqrt m) := by
  have hsa : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα
  have hsm : 1 ≤ Real.sqrt m := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt hm
  have h1 : Real.sqrt m / (Real.sqrt m / Real.sqrt α) = Real.sqrt α := by
    field_simp
  have hαeq : α = Real.sqrt α * Real.sqrt α := (Real.mul_self_sqrt hα.le).symm
  have h2 : α * (Real.sqrt m / Real.sqrt α) = Real.sqrt α * Real.sqrt m := by
    field_simp
    nlinarith [hαeq, hsa]
  rw [h1, h2]
  nlinarith [hsa, hsm]

/-- Lemma 5.2 of Khot–Moshkovitz.

A real-code encoding of a `±1` assignment fails the general low boundary test on the
subset `K` with probability at most `C √(α|K|)`, for every `α > 0`.

As for Lemma 4.1 the constant is universal: the `∃ C` binds outside `n`, `σ`, `K` and `α`.
For `K = ∅` both sides are `0` (the test never rejects, `generalLowBoundaryRejectProb_empty`),
and for `K = univ` the statement is Lemma 4.1 (`generalLowBoundaryRejectProb_univ`). -/
theorem lemma_5_2 :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ) (σ : Fin n → ℝ), (∀ i, σ i = 1 ∨ σ i = -1) →
        ∀ (K : Finset (Fin n)) (α : ℝ), 0 < α →
          generalLowBoundaryRejectProb n K α (realCode σ)
            ≤ C * Real.sqrt (α * K.card) := by
  refine ⟨24, by norm_num, ?_⟩
  intro n σ hσ K α hα0
  rcases Finset.eq_empty_or_nonempty K with hK | hK
  · subst hK
    rw [generalLowBoundaryRejectProb_empty]
    simp
  -- `|K| ≥ 1`, hence also `n ≥ 1`
  have hcard : 1 ≤ K.card := Finset.card_pos.mpr hK
  have hcardR : (1 : ℝ) ≤ (K.card : ℝ) := by exact_mod_cast hcard
  have hKn : K.card ≤ n := by simpa using Finset.card_le_card (Finset.subset_univ K)
  have hnR : (1 : ℝ) ≤ (n : ℝ) := le_trans hcardR (by exact_mod_cast hKn)
  have hva : 1 ≤ ((linearFormVar σ : NNReal) : ℝ) := by
    rw [linearFormVar_of_pm σ hσ]
    simpa using hnR
  have hvb : linearFormVar (restrictOn K σ) = (K.card : NNReal) := linearFormVar_restrictOn K σ hσ
  set R := Real.sqrt (K.card : ℝ) / Real.sqrt α with hR
  have hsa : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα0
  have hsm : (1 : ℝ) ≤ Real.sqrt (K.card : ℝ) := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt hcardR
  have hRpos : 0 < R := div_pos (by linarith) hsa
  rw [generalLowBoundaryRejectProb_realCode]
  refine le_trans (integral_prodDisagree_le σ (restrictOn K σ) (restrictOn K σ)
    hva hα0.le (noiseCoeff_nonneg α) hRpos) ?_
  rw [hvb]
  have hcast : (((K.card : NNReal) : NNReal) : ℝ) = (K.card : ℝ) := by simp
  rw [hcast]
  have hc : noiseCoeff α ≤ 1.5 * Real.sqrt α := noiseCoeff_le_sqrt α
  have hstep : 9 * noiseCoeff α * Real.sqrt (K.card : ℝ)
      ≤ 9 * (1.5 * Real.sqrt α) * Real.sqrt (K.card : ℝ) := by
    have : (0 : ℝ) ≤ Real.sqrt (K.card : ℝ) := by linarith
    nlinarith [hc, this]
  have hnum := lemma_5_2_numeric hcardR hα0
  have hsplit : Real.sqrt (α * (K.card : ℝ)) = Real.sqrt α * Real.sqrt (K.card : ℝ) :=
    Real.sqrt_mul hα0.le _
  rw [hsplit, hR]
  linarith

end

end UniqueGames.KhotMoshkovitz
