import Gaussian.NoiseStability.BorellDefs
import Gaussian.RobustBorell.Epigraph.PerLevelL2FromSymmDiff
import Gaussian.CDF.Measurability
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Epigraph (sets → functions) reduction for Borell's `J`

This file formalizes the sets-to-functions device of Mossel–Neeman.

For a measurable `f : ℝⁿ → (0,1)` define the **epigraph set** `E(f) ⊆ ℝⁿ⁺¹` by
`E(f) := { (z,x) | z ≤ Φ⁻¹(f(x)) }`.

Then:

1. `γⁿ⁺¹(E(f)) = E[f]` (mean identity, `gaussianMeasure_epigraphSet_eq_gaussianMean`).
2. `Stab_ρ(1_{E(f)}) = E_ρ[J(f(X), f(Y); ρ)]` (noise-stability identity,
   `gaussianNoiseStability_epigraphSet_eq_gaussianNoiseStabilityJ`).

Both identities are measure-theoretic and use only
* independence of coordinates in the product Gaussian,
* `Φ(Φ⁻¹(p)) = p` for `p ∈ (0,1)`,
* the formula for `borellJ` on `(0,1)²` as a rectangle probability.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory ProbabilityTheory

noncomputable section

variable {n : ℕ}

local notation3 "γ1" =>
  (ProbabilityTheory.gaussianReal 0 1)

local notation3 "γn" =>
  (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1))

local notation3 "γn1" =>
  (MeasureTheory.Measure.pi (fun _ : Fin (n + 1) => ProbabilityTheory.gaussianReal 0 1))

/-- The `ρ`-correlated Gaussian measure on `Fin n → ℝ × ℝ` (`n` independent bivariate pairs). -/
abbrev μn_biv (n : ℕ) (ρ : ℝ) : MeasureTheory.Measure (Fin n → ℝ × ℝ) :=
  MeasureTheory.Measure.pi (fun _ : Fin n => bivariateGaussian ρ)

/-- The `ρ`-correlated Gaussian measure on `Fin (n + 1) → ℝ × ℝ`. -/
abbrev μn1_biv (n : ℕ) (ρ : ℝ) : MeasureTheory.Measure (Fin (n + 1) → ℝ × ℝ) :=
  MeasureTheory.Measure.pi (fun _ : Fin (n + 1) => bivariateGaussian ρ)

/-! ## The epigraph set -/

/-- The last `n` coordinates `(x₁, …, xₙ)` of a point `x ∈ ℝⁿ⁺¹`. -/
def tail0 (x : Fin (n + 1) → ℝ) : Fin n → ℝ :=
  fun i => x (Fin.succ i)

/-- The epigraph set `E(f) = {x ∈ ℝⁿ⁺¹ | x₀ ≤ Φ⁻¹(f(x₁, …, xₙ))}`. -/
def epigraphSet (f : (Fin n → ℝ) → ℝ) : Set (Fin (n + 1) → ℝ) :=
  {x | x 0 ≤ stdNormalQuantile (f (tail0 (n := n) x))}

/-- The epigraph set as a subset of `ℝ × ℝⁿ`: `{(z, x) | z ≤ Φ⁻¹(f(x))}`. -/
def epigraphSetProd (f : (Fin n → ℝ) → ℝ) : Set (ℝ × (Fin n → ℝ)) :=
  {p | p.1 ≤ stdNormalQuantile (f p.2)}

lemma measurableSet_epigraphSetProd
    (f : (Fin n → ℝ) → ℝ) (hf : Measurable f) :
    MeasurableSet (epigraphSetProd (n := n) f) := by
  classical
  unfold epigraphSetProd
  refine measurableSet_le ?_ ?_
  · exact measurable_fst
  · exact (measurable_stdNormalQuantile.comp (hf.comp measurable_snd))

lemma measurableSet_epigraphSet
    (f : (Fin n → ℝ) → ℝ) (hf : Measurable f) :
    MeasurableSet (epigraphSet (n := n) f) := by
  classical
  unfold epigraphSet
  refine measurableSet_le ?_ ?_
  · exact measurable_pi_apply 0
  · have htail : Measurable (tail0 (n := n)) := by
      unfold tail0
      exact Measurable.of_eval (fun i => measurable_pi_apply (Fin.succ i))
    exact measurable_stdNormalQuantile.comp (hf.comp htail)

/-! ## A 1D helper: integrating the half-line indicator -/

set_option linter.unnecessarySimpa false in
lemma integral_indicator_Iic_eq_stdNormalCDF (a : ℝ) :
    (∫ z : ℝ, (if z ≤ a then (1 : ℝ) else 0) ∂γ1) = stdNormalCDF a := by
  -- Rewrite as an indicator integral and use `cdf_eq_real`.
  have hInd :
      (fun z : ℝ => (if z ≤ a then (1 : ℝ) else 0)) =
        Set.indicator (Set.Iic a) (fun _ : ℝ => (1 : ℝ)) := by
    funext z
    by_cases hz : z ∈ Set.Iic a <;> simp [Set.mem_Iic] at hz <;> simp [Set.indicator, hz]
  -- `∫ 1_{Iic a} = μ(Iic a)`.
  have hIic : MeasurableSet (Set.Iic a) := measurableSet_Iic
  have h1 :
      (∫ z : ℝ, Set.indicator (Set.Iic a) (fun _ : ℝ => (1 : ℝ)) z ∂γ1) =
        (γ1 (Set.Iic a)).toReal := by
    simpa [MeasureTheory.Measure.real] using
      (MeasureTheory.integral_indicator_one (μ := γ1) (s := Set.Iic a))
  -- Convert the measure of `Iic a` to the CDF.
  unfold stdNormalCDF
  have : IsProbabilityMeasure γ1 := ProbabilityTheory.instIsProbabilityMeasureGaussianReal 0 1
  simpa [hInd, ProbabilityTheory.cdf_eq_real] using (h1.trans rfl)

/-! ## Mean identity: `γⁿ⁺¹(E(f)) = E[f]` -/

/-- Mean identity: for measurable `f : ℝⁿ → (0,1)`, `E_γ[1_{E(f)}] = E_γ[f]`. -/
lemma gaussianMean_epigraphIndicator_eq
    (f : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f)
    (hf_strict : ∀ x, 0 < f x ∧ f x < 1) :
    gaussianMean (n + 1) (gaussianIndicator (n := n + 1) (epigraphSet (n := n) f)) =
      gaussianMean n f := by
  classical
  -- Split the `(n+1)`-dimensional Gaussian as `γ1 × γn` via `piFinSuccAbove`.
  let γ1' : MeasureTheory.Measure ℝ := ProbabilityTheory.gaussianReal 0 1
  let γn' : MeasureTheory.Measure (Fin n → ℝ) :=
    MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
  let γn1' : MeasureTheory.Measure (Fin (n + 1) → ℝ) :=
    MeasureTheory.Measure.pi (fun _ : Fin (n + 1) => ProbabilityTheory.gaussianReal 0 1)
  let e :
      (ℝ × (Fin n → ℝ)) ≃ᵐ (Fin (n + 1) → ℝ) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm
  have hmp :
      MeasureTheory.MeasurePreserving e (γ1'.prod γn') γn1' := by
    simpa [e, γ1', γn', γn1'] using
      (MeasureTheory.measurePreserving_piFinSuccAbove
        (μ := fun _ : Fin (n + 1) => ProbabilityTheory.gaussianReal 0 1)
        (i := (0 : Fin (n + 1)))).symm

  -- Change variables in the integral defining `gaussianMean`.
  unfold gaussianMean
  simp only [γ1', γn', γn1'] at hmp
  have hchange :
      (∫ x : Fin (n + 1) → ℝ, gaussianIndicator (n := n + 1) (epigraphSet (n := n) f) x ∂γn1') =
        ∫ p : ℝ × (Fin n → ℝ),
          gaussianIndicator (n := n + 1) (epigraphSet (n := n) f) (e p) ∂(γ1'.prod γn') := by
    rw [hmp.integral_comp e.measurableEmbedding]

  -- Simplify the indicator after inserting coordinates.
  have h_simp :
      (fun p : ℝ × (Fin n → ℝ) =>
        gaussianIndicator (n := n + 1) (epigraphSet (n := n) f) (e p)) =
        fun p : ℝ × (Fin n → ℝ) =>
          if p.1 ≤ stdNormalQuantile (f p.2) then 1 else 0 := by
    funext p
    have :
        (e p) 0 = p.1 := by
      simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
    have :
        tail0 (n := n) (e p) = p.2 := by
      funext i
      simp [tail0, e, MeasurableEquiv.piFinSuccAbove_symm_apply]
    simp [gaussianIndicator, setIndicator', epigraphSet, *]

  -- Integrate on the product space (Fubini).
  calc
    (∫ x : Fin (n + 1) → ℝ,
        gaussianIndicator (n := n + 1) (epigraphSet (n := n) f) x ∂γn1')
        = ∫ p : ℝ × (Fin n → ℝ),
            (if p.1 ≤ stdNormalQuantile (f p.2) then (1 : ℝ) else 0) ∂(γ1'.prod γn') := by
            simp only [h_simp] at hchange
            exact hchange
    _ = ∫ x : Fin n → ℝ,
          (∫ z : ℝ, (if z ≤ stdNormalQuantile (f x) then (1 : ℝ) else 0) ∂γ1') ∂γn' := by
          have hInt :
              MeasureTheory.Integrable
                (fun p : ℝ × (Fin n → ℝ) =>
                  (if p.1 ≤ stdNormalQuantile (f p.2) then (1 : ℝ) else 0))
                (γ1'.prod γn') := by
            refine MeasureTheory.Integrable.of_bound ?_ (1 : ℝ) ?_
            · have : Measurable fun p : ℝ × (Fin n → ℝ) =>
                  (if p.1 ≤ stdNormalQuantile (f p.2) then (1 : ℝ) else 0) := by
                have hS : MeasurableSet (epigraphSetProd (n := n) f) :=
                  measurableSet_epigraphSetProd (n := n) (f := f) hf_meas
                change Measurable (fun p : ℝ × (Fin n → ℝ) =>
                  if p.1 ≤ stdNormalQuantile (f p.2) then (1 : ℝ) else 0)
                exact Measurable.ite (measurableSet_le measurable_fst
                  (measurable_stdNormalQuantile.comp (hf_meas.comp measurable_snd)))
                  measurable_const measurable_const
              exact this.aestronglyMeasurable
            · refine Filter.Eventually.of_forall ?_
              intro p
              by_cases h : p.1 ≤ stdNormalQuantile (f p.2) <;> simp [h]
          -- Fubini: swap the product order, integrate over `γ1'` first, then over `γn'`.
          let g : (Fin n → ℝ) × ℝ → ℝ := fun q => if q.2 ≤ stdNormalQuantile (f q.1) then 1 else 0
          have hfg : (fun p : ℝ × (Fin n → ℝ) =>
              if p.1 ≤ stdNormalQuantile (f p.2) then (1 : ℝ) else 0) =
              fun p => g p.swap := by funext p; simp [g, Prod.swap]
          rw [hfg, MeasureTheory.integral_prod_swap (f := g)]
          have hgInt : MeasureTheory.Integrable g (γn'.prod γ1') := by
            refine MeasureTheory.Integrable.of_bound ?_ 1 ?_
            · exact (Measurable.ite (measurableSet_le measurable_snd
                (measurable_stdNormalQuantile.comp (hf_meas.comp measurable_fst)))
                measurable_const measurable_const).aestronglyMeasurable
            · refine Filter.Eventually.of_forall ?_
              intro q
              simp only [g]
              split_ifs <;> simp
          rw [MeasureTheory.integral_prod g hgInt]
    _ = ∫ x : Fin n → ℝ, f x ∂γn' := by
          -- Evaluate the inner integral using `Φ(Φ⁻¹(p)) = p`.
          refine MeasureTheory.integral_congr_ae ?_
          filter_upwards with x
          have hx := hf_strict x
          have hinner :
              (∫ z : ℝ, (if z ≤ stdNormalQuantile (f x) then (1 : ℝ) else 0) ∂γ1') = f x := by
            -- `∫ 1_{(-∞,q]} = Φ(q)` and `Φ(q(p)) = p`.
            have : (∫ z : ℝ, (if z ≤ stdNormalQuantile (f x) then (1 : ℝ) else 0) ∂γ1') =
                stdNormalCDF (stdNormalQuantile (f x)) := by
              simp only [γ1']
              simpa using (integral_indicator_Iic_eq_stdNormalCDF (a := stdNormalQuantile (f x)))
            have hq : stdNormalCDF (stdNormalQuantile (f x)) = f x :=
              stdNormalQuantile_spec (f x) hx.1 hx.2
            simpa [this] using hq
          simp [hinner]
    _ = gaussianMean n f := by
          simp [γn']

/-- Mean identity in measure form: `γⁿ⁺¹(E(f)) = E_γ[f]` for measurable `f : ℝⁿ → (0,1)`. -/
lemma gaussianMeasure_epigraphSet_eq_gaussianMean
    (f : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f)
    (hf_strict : ∀ x, 0 < f x ∧ f x < 1) :
    gaussianMeasure' (n + 1) (epigraphSet (n := n) f) = gaussianMean n f := by
  classical
  have hA : MeasurableSet (epigraphSet (n := n) f) :=
    measurableSet_epigraphSet (n := n) (f := f) hf_meas
  have hmean :
      gaussianMean (n + 1) (gaussianIndicator (n := n + 1) (epigraphSet (n := n) f)) =
        gaussianMeasure' (n + 1) (epigraphSet (n := n) f) :=
    gaussianMean_gaussianIndicator (n := n + 1) (A := epigraphSet (n := n) f) hA
  have h := gaussianMean_epigraphIndicator_eq (n := n) (f := f) hf_meas hf_strict
  linarith

/-! ## Noise-stability identity: `Stab_ρ(1_{E(f)}) = E_ρ[J(f,f;ρ)]` -/

/-- For `u, v ∈ (0,1)`, `J(u, v; ρ)` is the `ρ`-correlated Gaussian probability of the quadrant
`(-∞, Φ⁻¹(u)] × (-∞, Φ⁻¹(v)]`. -/
lemma borellJ_eq_integral_indicator_rectangle
    (ρ u v : ℝ) (hu : 0 < u ∧ u < 1) (hv : 0 < v ∧ v < 1) :
    (∫ z : ℝ × ℝ,
      (if z.1 ≤ stdNormalQuantile u ∧ z.2 ≤ stdNormalQuantile v then (1 : ℝ) else 0)
        ∂(bivariateGaussian ρ)) = borellJ u v ρ := by
  classical
  -- On `(0,1)×(0,1)`, `borellJ` is definitionally the rectangle probability.
  have hborell :
      borellJ u v ρ =
        (bivariateGaussian ρ).real
          (Set.Iic (stdNormalQuantile u) ×ˢ Set.Iic (stdNormalQuantile v)) := by
    unfold borellJ
    have hu0 : ¬ (u ≤ 0 ∨ v ≤ 0) := by
      intro h
      rcases h with h | h
      · exact not_lt_of_ge h hu.1
      · exact not_lt_of_ge h hv.1
    have hu1 : ¬ (u ≥ 1 ∧ v ≥ 1) := by
      intro h
      exact not_lt_of_ge h.1 hu.2
    have hu1' : ¬ u ≥ 1 := by intro h; exact not_lt_of_ge h hu.2
    have hv1' : ¬ v ≥ 1 := by intro h; exact not_lt_of_ge h hv.2
    simp [hu0, hu1', hv1']

  -- The integral of the rectangle indicator is the rectangle measure (as a real).
  have hInd :
      (fun z : ℝ × ℝ =>
        (if z.1 ≤ stdNormalQuantile u ∧ z.2 ≤ stdNormalQuantile v then (1 : ℝ) else 0)) =
        Set.indicator
          (Set.Iic (stdNormalQuantile u) ×ˢ Set.Iic (stdNormalQuantile v))
          (fun _ : ℝ × ℝ => (1 : ℝ)) := by
    funext z
    simp only [Set.indicator, Set.mem_prod, Set.mem_Iic]
  have hMeas :
      MeasurableSet (Set.Iic (stdNormalQuantile u) ×ˢ Set.Iic (stdNormalQuantile v)) := by
    exact (measurableSet_Iic.prod measurableSet_Iic)
  have hInt :
      (∫ z : ℝ × ℝ,
        Set.indicator
            (Set.Iic (stdNormalQuantile u) ×ˢ Set.Iic (stdNormalQuantile v))
            (fun _ : ℝ × ℝ => (1 : ℝ)) z ∂(bivariateGaussian ρ)) =
        ((bivariateGaussian ρ)
          (Set.Iic (stdNormalQuantile u) ×ˢ Set.Iic (stdNormalQuantile v))).toReal := by
    simp [MeasureTheory.Measure.real]
  simp [hInd, hborell, MeasureTheory.Measure.real]

/-- The two-function epigraph set in `(ℝ × ℝ)ⁿ⁺¹`: pairs with
`x₀ ≤ Φ⁻¹(f(x₁, …, xₙ))` and `y₀ ≤ Φ⁻¹(g(y₁, …, yₙ))`. -/
def epigraphSetBiv (f g : (Fin n → ℝ) → ℝ) : Set (Fin (n + 1) → ℝ × ℝ) :=
  {xy |
    (xy 0).1 ≤ stdNormalQuantile (f (fun i : Fin n => (xy (Fin.succ i)).1)) ∧
    (xy 0).2 ≤ stdNormalQuantile (g (fun i : Fin n => (xy (Fin.succ i)).2))}

/-- Noise-stability identity: for measurable `f : ℝⁿ → (0,1)`,
`Stab_ρ(1_{E(f)}) = E_ρ[J(f(X), f(Y); ρ)]`. -/
lemma gaussianNoiseStability_epigraphSet_eq_gaussianNoiseStabilityJ
    (f : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f)
    (hf_strict : ∀ x, 0 < f x ∧ f x < 1)
    (ρ : ℝ) :
    gaussianNoiseStability (n + 1) ρ (gaussianIndicator (n := n + 1) (epigraphSet (n := n) f)) =
      gaussianNoiseStabilityJ' n ρ f f := by
  classical
  unfold gaussianNoiseStability gaussianNoiseStabilityJ'
  let μn' : MeasureTheory.Measure (Fin n → ℝ × ℝ) :=
    MeasureTheory.Measure.pi (fun _ : Fin n => bivariateGaussian ρ)
  let μn1' : MeasureTheory.Measure (Fin (n + 1) → ℝ × ℝ) :=
    MeasureTheory.Measure.pi (fun _ : Fin (n + 1) => bivariateGaussian ρ)
  -- Split the correlated measure `μn1'` as `(bivariateGaussian ρ) × μn'` via `piFinSuccAbove`.
  let e :
      (ℝ × ℝ) × (Fin n → ℝ × ℝ) ≃ᵐ (Fin (n + 1) → ℝ × ℝ) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ × ℝ) 0).symm
  have hmp :
      MeasureTheory.MeasurePreserving e ((bivariateGaussian ρ).prod μn') μn1' := by
    simpa [e, μn', μn1'] using
      (MeasureTheory.measurePreserving_piFinSuccAbove
        (μ := fun _ : Fin (n + 1) => bivariateGaussian ρ) (i := (0 : Fin (n + 1)))).symm

  -- Change variables in the integral over `μn1'`.
  have hchange :
      (∫ xy : Fin (n + 1) → ℝ × ℝ,
          gaussianIndicator (n := n + 1) (epigraphSet (n := n) f) (fun i => (xy i).1) *
            gaussianIndicator (n := n + 1) (epigraphSet (n := n) f) (fun i => (xy i).2) ∂μn1') =
        ∫ p : (ℝ × ℝ) × (Fin n → ℝ × ℝ),
          gaussianIndicator (n := n + 1) (epigraphSet (n := n) f) (fun i => (e p i).1) *
            gaussianIndicator (n := n + 1) (epigraphSet (n := n) f) (fun i => (e p i).2)
            ∂((bivariateGaussian ρ).prod μn') := by
    have h := hmp.integral_comp e.measurableEmbedding
      (fun xy : Fin (n + 1) → ℝ × ℝ =>
        gaussianIndicator (n := n + 1) (epigraphSet (n := n) f) (fun i => (xy i).1) *
          gaussianIndicator (n := n + 1) (epigraphSet (n := n) f) (fun i => (xy i).2))
    exact h.symm

  -- Simplify the integrand after inserting at coordinate `0`.
  have h_simp :
      (fun p : (ℝ × ℝ) × (Fin n → ℝ × ℝ) =>
        gaussianIndicator (n := n + 1) (epigraphSet (n := n) f) (fun i => (e p i).1) *
          gaussianIndicator (n := n + 1) (epigraphSet (n := n) f) (fun i => (e p i).2)) =
        fun p : (ℝ × ℝ) × (Fin n → ℝ × ℝ) =>
          if p.1.1 ≤ stdNormalQuantile (f (fun i : Fin n => (p.2 i).1)) ∧
             p.1.2 ≤ stdNormalQuantile (f (fun i : Fin n => (p.2 i).2)) then 1 else 0 := by
    funext p
    have h0 :
        e p 0 = p.1 := by
      simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
    have hs :
        ∀ i : Fin n, e p (Fin.succ i) = p.2 i := by
      intro i
      simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
    have hx :
        gaussianIndicator (n := n + 1) (epigraphSet (n := n) f) (fun i => (e p i).1) =
          (if p.1.1 ≤ stdNormalQuantile (f (fun i : Fin n => (p.2 i).1)) then 1 else 0) := by
      have hhead : (fun i => (e p i).1) 0 = p.1.1 := by simp [h0]
      have htail : tail0 (n := n) (fun i => (e p i).1) = fun i : Fin n => (p.2 i).1 := by
        funext i
        simp [tail0, hs i]
      simp [gaussianIndicator, setIndicator', epigraphSet, hhead, htail]
    have hy :
        gaussianIndicator (n := n + 1) (epigraphSet (n := n) f) (fun i => (e p i).2) =
          (if p.1.2 ≤ stdNormalQuantile (f (fun i : Fin n => (p.2 i).2)) then 1 else 0) := by
      have hhead : (fun i => (e p i).2) 0 = p.1.2 := by simp [h0]
      have htail : tail0 (n := n) (fun i => (e p i).2) = fun i : Fin n => (p.2 i).2 := by
        funext i
        simp [tail0, hs i]
      simp [gaussianIndicator, setIndicator', epigraphSet, hhead, htail]
    by_cases h1 : p.1.1 ≤ stdNormalQuantile (f (fun i : Fin n => (p.2 i).1))
    · by_cases h2 : p.1.2 ≤ stdNormalQuantile (f (fun i : Fin n => (p.2 i).2))
      · simp [hx, hy, h1, h2]
      · simp [hx, hy, h1, h2]
    · simp [hx, hy, h1]

  -- Apply Fubini on the product `((bivariateGaussian ρ) × μn ρ)`.
  calc
    (∫ xy : Fin (n + 1) → ℝ × ℝ,
          gaussianIndicator (n := n + 1) (epigraphSet (n := n) f) (fun i => (xy i).1) *
            gaussianIndicator (n := n + 1) (epigraphSet (n := n) f) (fun i => (xy i).2) ∂μn1')
        = ∫ p : (ℝ × ℝ) × (Fin n → ℝ × ℝ),
            (if p.1.1 ≤ stdNormalQuantile (f (fun i : Fin n => (p.2 i).1)) ∧
                p.1.2 ≤ stdNormalQuantile (f (fun i : Fin n => (p.2 i).2)) then (1 : ℝ) else 0)
            ∂((bivariateGaussian ρ).prod μn') := by
            simpa [h_simp] using hchange
    _ = ∫ xy : Fin n → ℝ × ℝ,
          (∫ z : ℝ × ℝ,
              (if z.1 ≤ stdNormalQuantile (f (fun i : Fin n => (xy i).1)) ∧
                  z.2 ≤ stdNormalQuantile (f (fun i : Fin n => (xy i).2)) then (1 : ℝ) else 0)
              ∂(bivariateGaussian ρ)) ∂μn' := by
          have hInt :
              MeasureTheory.Integrable
                (fun p : (ℝ × ℝ) × (Fin n → ℝ × ℝ) =>
                  (if p.1.1 ≤ stdNormalQuantile (f (fun i : Fin n => (p.2 i).1)) ∧
                      p.1.2 ≤ stdNormalQuantile (f (fun i : Fin n => (p.2 i).2)) then (1 : ℝ) else 0))
                ((bivariateGaussian ρ).prod μn') := by
            refine MeasureTheory.Integrable.of_bound ?_ (1 : ℝ) ?_
            ·           -- The integrand is an indicator of a measurable set.
              have hmeas :
                  Measurable fun p : (ℝ × ℝ) × (Fin n → ℝ × ℝ) =>
                    (if p.1.1 ≤ stdNormalQuantile (f (fun i : Fin n => (p.2 i).1)) ∧
                        p.1.2 ≤ stdNormalQuantile (f (fun i : Fin n => (p.2 i).2)) then (1 : ℝ) else 0) := by
                have hp2_fst : Measurable fun p : (ℝ × ℝ) × (Fin n → ℝ × ℝ) =>
                    (fun i : Fin n => (p.2 i).1) := by
                  refine Measurable.of_eval ?_
                  intro i
                  exact ((measurable_pi_apply i).comp measurable_snd).fst
                have hp2_snd : Measurable fun p : (ℝ × ℝ) × (Fin n → ℝ × ℝ) =>
                    (fun i : Fin n => (p.2 i).2) := by
                  refine Measurable.of_eval ?_
                  intro i
                  exact ((measurable_pi_apply i).comp measurable_snd).snd
                have hq1 : Measurable fun p : (ℝ × ℝ) × (Fin n → ℝ × ℝ) =>
                    stdNormalQuantile (f (fun i : Fin n => (p.2 i).1)) :=
                  measurable_stdNormalQuantile.comp (hf_meas.comp hp2_fst)
                have hq2 : Measurable fun p : (ℝ × ℝ) × (Fin n → ℝ × ℝ) =>
                    stdNormalQuantile (f (fun i : Fin n => (p.2 i).2)) :=
                  measurable_stdNormalQuantile.comp (hf_meas.comp hp2_snd)
                have hp11 : Measurable fun p : (ℝ × ℝ) × (Fin n → ℝ × ℝ) => p.1.1 :=
                  measurable_fst.fst
                have hp12 : Measurable fun p : (ℝ × ℝ) × (Fin n → ℝ × ℝ) => p.1.2 :=
                  measurable_fst.snd
                have hset : MeasurableSet {p : (ℝ × ℝ) × (Fin n → ℝ × ℝ) |
                    p.1.1 ≤ stdNormalQuantile (f (fun i : Fin n => (p.2 i).1)) ∧
                    p.1.2 ≤ stdNormalQuantile (f (fun i : Fin n => (p.2 i).2))} :=
                  (measurableSet_le hp11 hq1).inter (measurableSet_le hp12 hq2)
                exact Measurable.ite hset measurable_const measurable_const
              exact hmeas.aestronglyMeasurable
            · refine Filter.Eventually.of_forall ?_
              intro p
              by_cases h :
                  p.1.1 ≤ stdNormalQuantile (f (fun i : Fin n => (p.2 i).1)) ∧
                    p.1.2 ≤ stdNormalQuantile (f (fun i : Fin n => (p.2 i).2)) <;>
                simp [h]
          -- Swap the product order so the inner integral is over the bivariate Gaussian.
          let g : (Fin n → ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun q =>
            if q.2.1 ≤ stdNormalQuantile (f (fun i : Fin n => (q.1 i).1)) ∧
               q.2.2 ≤ stdNormalQuantile (f (fun i : Fin n => (q.1 i).2)) then 1 else 0
          have hfg : (fun p : (ℝ × ℝ) × (Fin n → ℝ × ℝ) =>
              if p.1.1 ≤ stdNormalQuantile (f (fun i : Fin n => (p.2 i).1)) ∧
                 p.1.2 ≤ stdNormalQuantile (f (fun i : Fin n => (p.2 i).2)) then (1 : ℝ) else 0) =
              fun p => g p.swap := by funext p; simp [g, Prod.swap]
          rw [hfg, MeasureTheory.integral_prod_swap (f := g)]
          have hgInt : MeasureTheory.Integrable g (μn'.prod (bivariateGaussian ρ)) := by
            refine MeasureTheory.Integrable.of_bound ?_ 1 ?_
            · have hmeas_g : Measurable g := by
                have hp1_fst : Measurable fun q : (Fin n → ℝ × ℝ) × (ℝ × ℝ) =>
                    (fun i : Fin n => (q.1 i).1) := by
                  refine Measurable.of_eval ?_
                  intro i
                  exact ((measurable_pi_apply i).comp measurable_fst).fst
                have hp1_snd : Measurable fun q : (Fin n → ℝ × ℝ) × (ℝ × ℝ) =>
                    (fun i : Fin n => (q.1 i).2) := by
                  refine Measurable.of_eval ?_
                  intro i
                  exact ((measurable_pi_apply i).comp measurable_fst).snd
                have hq1 : Measurable fun q : (Fin n → ℝ × ℝ) × (ℝ × ℝ) =>
                    stdNormalQuantile (f (fun i : Fin n => (q.1 i).1)) :=
                  measurable_stdNormalQuantile.comp (hf_meas.comp hp1_fst)
                have hq2 : Measurable fun q : (Fin n → ℝ × ℝ) × (ℝ × ℝ) =>
                    stdNormalQuantile (f (fun i : Fin n => (q.1 i).2)) :=
                  measurable_stdNormalQuantile.comp (hf_meas.comp hp1_snd)
                have hp21 : Measurable fun q : (Fin n → ℝ × ℝ) × (ℝ × ℝ) => q.2.1 :=
                  measurable_snd.fst
                have hp22 : Measurable fun q : (Fin n → ℝ × ℝ) × (ℝ × ℝ) => q.2.2 :=
                  measurable_snd.snd
                have hset : MeasurableSet {q : (Fin n → ℝ × ℝ) × (ℝ × ℝ) |
                    q.2.1 ≤ stdNormalQuantile (f (fun i : Fin n => (q.1 i).1)) ∧
                    q.2.2 ≤ stdNormalQuantile (f (fun i : Fin n => (q.1 i).2))} :=
                  (measurableSet_le hp21 hq1).inter (measurableSet_le hp22 hq2)
                exact Measurable.ite hset measurable_const measurable_const
              exact hmeas_g.aestronglyMeasurable
            · refine Filter.Eventually.of_forall ?_
              intro q
              simp only [g]
              split_ifs <;> simp
          rw [MeasureTheory.integral_prod g hgInt]
    _ = ∫ xy : Fin n → ℝ × ℝ,
          borellJ (f (fun i => (xy i).1)) (f (fun i => (xy i).2)) ρ ∂μn' := by
          -- Identify the inner integral with `borellJ`.
          refine MeasureTheory.integral_congr_ae ?_
          filter_upwards with xy
          have hu := hf_strict (fun i => (xy i).1)
          have hv := hf_strict (fun i => (xy i).2)
          have :
              (∫ z : ℝ × ℝ,
                  (if z.1 ≤ stdNormalQuantile (f (fun i : Fin n => (xy i).1)) ∧
                      z.2 ≤ stdNormalQuantile (f (fun i : Fin n => (xy i).2)) then (1 : ℝ) else 0)
                ∂(bivariateGaussian ρ)) =
                borellJ (f (fun i => (xy i).1)) (f (fun i => (xy i).2)) ρ := by
            exact borellJ_eq_integral_indicator_rectangle (ρ := ρ)
              (u := f (fun i => (xy i).1)) (v := f (fun i => (xy i).2)) hu hv
          simp [this]
end
end Gaussian.RobustBorell
