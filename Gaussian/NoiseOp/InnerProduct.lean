import Gaussian.NoiseOp.Basic
import Gaussian.NoiseStability.Expectation
import Gaussian.Bivariate.Coupling.TwoCoeff
import Gaussian.Measure.Notation

/-!
# Inner products of Gaussian noise operators

This file proves the two-coefficient coupling identity

`E[(U_α f)(X) (U_β g)(X)] = E_{ρ = αβ}[f(X) g(Y)]`

for the Gaussian noise operator `U_ρ = gaussianNoiseOp n ρ` and bounded measurable `f, g`, where
`(X, Y)` is a `ρ`-correlated Gaussian pair and `|α|, |β| ≤ 1`.

In the time-reversal argument of Mossel–Neeman (*Robust optimality of Gaussian noise
stability*) it rewrites `L²` norms of time-shifted Ornstein–Uhlenbeck smoothings in terms of
bivariate Gaussian rectangle probabilities.
-/

namespace Gaussian

open scoped BigOperators
open Real _root_.MeasureTheory ProbabilityTheory

noncomputable section

variable {n : ℕ}

/-- The standard Gaussian measure on `ℝ × (ℝ × ℝ)`. -/
abbrev γ3 : Measure (ℝ × (ℝ × ℝ)) := (γ.prod (γ.prod γ))

/-- The product over `Fin n` of standard Gaussian measures on `ℝ × (ℝ × ℝ)`. -/
abbrev γn3 (n : ℕ) : Measure (Fin n → ℝ × (ℝ × ℝ)) :=
  Measure.pi fun _ : Fin n => γ3

/-- The measurable equivalence `(Fin n → ℝ × (ℝ × ℝ)) ≃ (Fin n → ℝ) × (Fin n → ℝ × ℝ)` splitting
off the first component of each triple. -/
abbrev e1 (n : ℕ) :
    (Fin n → ℝ × (ℝ × ℝ)) ≃ᵐ (Fin n → ℝ) × (Fin n → ℝ × ℝ) :=
  MeasurableEquiv.arrowProdEquivProdArrow ℝ (ℝ × ℝ) (Fin n)

/-- The measurable equivalence `(Fin n → ℝ × ℝ) ≃ (Fin n → ℝ) × (Fin n → ℝ)`. -/
abbrev e2 (n : ℕ) :
    (Fin n → ℝ × ℝ) ≃ᵐ (Fin n → ℝ) × (Fin n → ℝ) :=
  MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n)

/-- The measurable equivalence between `n`-tuples of triples and triples of `n`-vectors. -/
abbrev eAssoc (n : ℕ) :
    (Fin n → ℝ × (ℝ × ℝ)) ≃ᵐ (Fin n → ℝ) × ((Fin n → ℝ) × (Fin n → ℝ)) :=
  (e1 n).trans <|
    (MeasurableEquiv.refl _).prodCongr <|
      (e2 n)

/-- `eAssoc n` carries the product of standard Gaussians on `Fin n → ℝ × (ℝ × ℝ)` to the triple
product `γn n ⊗ (γn n ⊗ γn n)`. -/
lemma measurePreserving_eAssoc (n : ℕ) :
    MeasurePreserving (eAssoc n)
      (γn3 n) ((γn n).prod ((γn n).prod (γn n))) := by
  classical
  -- `eAssoc` is a composition of two standard `arrowProdEquivProdArrow` equivalences.
  have h1 :
      MeasurePreserving (e1 n) (γn3 n) ((γn n).prod (Measure.pi fun _ : Fin n => (γ.prod γ))) :=
    MeasureTheory.measurePreserving_arrowProdEquivProdArrow ℝ (ℝ × ℝ) (Fin n)
      (fun _ : Fin n => γ) (fun _ : Fin n => γ.prod γ)
  have h2 :
      MeasurePreserving (e2 n) (Measure.pi fun _ : Fin n => (γ.prod γ)) ((γn n).prod (γn n)) :=
    MeasureTheory.measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n)
      (fun _ : Fin n => γ) (fun _ : Fin n => γ)
  have h2' :
      MeasurePreserving (Prod.map (fun x : Fin n → ℝ => x) (e2 n))
        ((γn n).prod (Measure.pi fun _ : Fin n => γ.prod γ))
        ((γn n).prod ((γn n).prod (γn n))) := by
    -- product of measure-preserving maps
    have hid : MeasurePreserving (fun x : Fin n → ℝ => x) (γn n) (γn n) := by
      change MeasurePreserving (id : (Fin n → ℝ) → (Fin n → ℝ)) (γn n) (γn n)
      exact MeasurePreserving.id (μ := γn n)
    simpa using (MeasurePreserving.prod hid h2)
  -- Compose the two measure-preserving maps.
  have hcomp : MeasurePreserving ((Prod.map (fun x : Fin n → ℝ => x) (e2 n)) ∘ (e1 n))
      (γn3 n) ((γn n).prod ((γn n).prod (γn n))) :=
    MeasurePreserving.comp h2' h1
  -- `eAssoc` is definitionally equal to this composition.
  change MeasurePreserving ((Prod.map (fun x : Fin n → ℝ => x) (e2 n)) ∘ (e1 n))
    (γn3 n) ((γn n).prod ((γn n).prod (γn n)))
  exact hcomp

/-!
## Main identity
-/

/-- Applying the coupling map `(x, z₁, z₂) ↦ (αx + √(1-α²) z₁, βx + √(1-β²) z₂)` in each coordinate
pushes the product of standard Gaussians on triples forward to the product of
`αβ`-correlated bivariate Gaussians, for `α², β² ≤ 1`. -/
lemma gaussianPi3_map_twoCoeffCoupling
    (α β : ℝ) (hα : α ^ 2 ≤ 1) (hβ : β ^ 2 ≤ 1) :
    (γn3 n).map (fun xyz : Fin n → ℝ × (ℝ × ℝ) => fun i => BivariateGaussian.twoCoeffCoupling α β (xyz i)) =
      Measure.pi (fun _ : Fin n => bivariateGaussian (α * β)) := by
  classical
  -- `Measure.pi_map_pi` lifts the 1D coupling statement coordinatewise.
  unfold γn3
  have h_map :=
    Measure.pi_map_pi
      (μ := fun _ : Fin n => γ3)
      (f := fun _ : Fin n => BivariateGaussian.twoCoeffCoupling α β)
      (fun _ => (BivariateGaussian.measurable_twoCoeffCoupling (α := α) (β := β)).aemeasurable)
  -- Rewrite each 1D marginal map to `bivariateGaussian (α*β)`.
  simpa [γ3, γ] using
    (h_map.trans <| by
      congr 1
      funext _i
      simpa [γ3, γ] using
        (BivariateGaussian.bivariateGaussian_map_twoCoeffCoupling (α := α) (β := β) hα hβ))

/--
Two-coefficient inner-product identity for the Gaussian noise operator: for `α², β² ≤ 1` and
bounded measurable `f, g`,

`E[(U_α f)(X) (U_β g)(X)] = E_{ρ = αβ}[f(X) g(Y)]`,

where `(X, Y)` is an `αβ`-correlated Gaussian pair (`gaussianExpectation`).
-/
theorem gaussianMean_gaussianNoiseOp_mul_gaussianNoiseOp_eq_gaussianExpectation
    (α β : ℝ) (hα : α ^ 2 ≤ 1) (hβ : β ^ 2 ≤ 1)
    (f g : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_bdd : ∃ M : ℝ, ∀ x, |f x| ≤ M)
    (hg_bdd : ∃ M : ℝ, ∀ x, |g x| ≤ M) :
    gaussianMean n (fun x => gaussianNoiseOp n α f x * gaussianNoiseOp n β g x) =
      gaussianExpectation (n := n) (α * β) (fun x y => f x * g y) := by
  classical
  -- Expand `gaussianMean` and both noise operators as iterated integrals.
  unfold gaussianMean gaussianNoiseOp
  -- Rewrite the pointwise product of integrals as an integral over the product space.
  have h_lhs :
      (∫ x : Fin n → ℝ,
          (∫ z₁ : Fin n → ℝ,
              f (fun i => α * x i + Real.sqrt (1 - α ^ 2) * z₁ i)
              ∂gaussianPi n) *
            (∫ z₂ : Fin n → ℝ,
              g (fun i => β * x i + Real.sqrt (1 - β ^ 2) * z₂ i)
              ∂gaussianPi n) ∂gaussianPi n) =
        ∫ x : Fin n → ℝ, ∫ z : (Fin n → ℝ) × (Fin n → ℝ),
            f (fun i => α * x i + Real.sqrt (1 - α ^ 2) * z.1 i) *
              g (fun i => β * x i + Real.sqrt (1 - β ^ 2) * z.2 i)
            ∂((gaussianPi n).prod (gaussianPi n)) ∂gaussianPi n := by
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards with x
    -- `integral_prod_mul` combines two independent integrals.
    simpa using
      (MeasureTheory.integral_prod_mul (μ := gaussianPi n) (ν := gaussianPi n)
        (f := fun z₁ : Fin n → ℝ =>
          f (fun i => α * x i + Real.sqrt (1 - α ^ 2) * z₁ i))
        (g := fun z₂ : Fin n → ℝ =>
          g (fun i => β * x i + Real.sqrt (1 - β ^ 2) * z₂ i))).symm

  -- Turn the iterated integral into an integral over the triple product measure.
  let H : (Fin n → ℝ) × ((Fin n → ℝ) × (Fin n → ℝ)) → ℝ := fun p =>
    f (fun i => α * p.1 i + Real.sqrt (1 - α ^ 2) * p.2.1 i) *
      g (fun i => β * p.1 i + Real.sqrt (1 - β ^ 2) * p.2.2 i)
  have hIntH :
      Integrable H ((gaussianPi n).prod ((gaussianPi n).prod (gaussianPi n))) := by
    rcases hf_bdd with ⟨Mf, hMf⟩
    rcases hg_bdd with ⟨Mg, hMg⟩
    refine Integrable.of_bound ?_ (Mf * Mg) ?_
    · have hmeas1 :
          Measurable
              (fun p : (Fin n → ℝ) × ((Fin n → ℝ) × (Fin n → ℝ)) =>
                fun i =>
                  α * p.1 i + Real.sqrt (1 - α ^ 2) * p.2.1 i) := by
        refine Measurable.of_eval ?_
        intro i
        exact
          (measurable_const.mul ((measurable_pi_apply i).comp measurable_fst)).add
            (measurable_const.mul
              ((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)))
      have hmeas2 :
          Measurable
              (fun p : (Fin n → ℝ) × ((Fin n → ℝ) × (Fin n → ℝ)) =>
                fun i =>
                  β * p.1 i + Real.sqrt (1 - β ^ 2) * p.2.2 i) := by
        refine Measurable.of_eval ?_
        intro i
        exact
          (measurable_const.mul ((measurable_pi_apply i).comp measurable_fst)).add
            (measurable_const.mul
              ((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd)))
      have hmeasH : Measurable H := by
        -- `H` is a product of measurable compositions.
        have hf' :
            Measurable
              (fun p : (Fin n → ℝ) × ((Fin n → ℝ) × (Fin n → ℝ)) =>
                f (fun i => α * p.1 i + Real.sqrt (1 - α ^ 2) * p.2.1 i)) :=
          hf_meas.comp hmeas1
        have hg' :
            Measurable
              (fun p : (Fin n → ℝ) × ((Fin n → ℝ) × (Fin n → ℝ)) =>
                g (fun i => β * p.1 i + Real.sqrt (1 - β ^ 2) * p.2.2 i)) :=
          hg_meas.comp hmeas2
        change Measurable
          ((fun p : (Fin n → ℝ) × ((Fin n → ℝ) × (Fin n → ℝ)) =>
              f (fun i => α * p.1 i + Real.sqrt (1 - α ^ 2) * p.2.1 i)) *
            fun p =>
              g (fun i => β * p.1 i + Real.sqrt (1 - β ^ 2) * p.2.2 i))
        exact hf'.mul hg'
      exact hmeasH.aestronglyMeasurable
    · filter_upwards with p
      have hf1 : |f (fun i => α * p.1 i + Real.sqrt (1 - α ^ 2) * p.2.1 i)| ≤ Mf := hMf _
      have hg1 : |g (fun i => β * p.1 i + Real.sqrt (1 - β ^ 2) * p.2.2 i)| ≤ Mg := hMg _
      have habs :
          |f (fun i => α * p.1 i + Real.sqrt (1 - α ^ 2) * p.2.1 i) *
              g (fun i => β * p.1 i + Real.sqrt (1 - β ^ 2) * p.2.2 i)| ≤
            Mf * Mg := by
        simpa [abs_mul] using
          mul_le_mul hf1 hg1 (abs_nonneg _) (le_trans (abs_nonneg _) hf1)
      simpa [Real.norm_eq_abs, H] using habs

  have h_lhs' :
      (∫ x : Fin n → ℝ, ∫ z : (Fin n → ℝ) × (Fin n → ℝ),
          f (fun i => α * x i + Real.sqrt (1 - α ^ 2) * z.1 i) *
            g (fun i => β * x i + Real.sqrt (1 - β ^ 2) * z.2 i)
          ∂((gaussianPi n).prod (gaussianPi n)) ∂gaussianPi n) =
        ∫ p : (Fin n → ℝ) × ((Fin n → ℝ) × (Fin n → ℝ)), H p
          ∂((gaussianPi n).prod ((gaussianPi n).prod (gaussianPi n))) := by
    -- Apply Fubini on `gaussianPi n × (gaussianPi n × gaussianPi n)`.
    have hFub := (MeasureTheory.integral_prod (μ := gaussianPi n) (ν := (gaussianPi n).prod (gaussianPi n))
      (f := fun p : (Fin n → ℝ) × ((Fin n → ℝ) × (Fin n → ℝ)) => H p) hIntH)
    -- `H (x,(z1,z2))` matches the integrand.
    simpa [H, MeasureTheory.integral_prod] using hFub.symm

  -- Transport the triple-product integral to the “arrow of triples” model `γn3` via `eAssoc`.
  have h_transport :
      (∫ p : (Fin n → ℝ) × ((Fin n → ℝ) × (Fin n → ℝ)), H p
          ∂((gaussianPi n).prod ((gaussianPi n).prod (gaussianPi n)))) =
        ∫ xyz : Fin n → ℝ × (ℝ × ℝ), H ((eAssoc n) xyz) ∂(γn3 n) := by
    -- `integral_comp'` gives `∫ H ∘ eAssoc = ∫ H`; we use `Eq.symm`.
    simpa using (measurePreserving_eAssoc (n := n)).integral_comp' H |>.symm

  -- The coordinatewise two-coefficient coupling map.
  let c : (Fin n → ℝ × (ℝ × ℝ)) → (Fin n → ℝ × ℝ) :=
    fun xyz i => BivariateGaussian.twoCoeffCoupling α β (xyz i)
  -- The bivariate integrand.
  let k : (Fin n → ℝ × ℝ) → ℝ := fun xy =>
    f (fun i => (xy i).1) * g (fun i => (xy i).2)
  have hk_meas : Measurable k := by
    have hproj1 : Measurable (fun xy : Fin n → ℝ × ℝ => fun i => (xy i).1) :=
      Measurable.of_eval fun i => measurable_fst.comp (measurable_pi_apply i)
    have hproj2 : Measurable (fun xy : Fin n → ℝ × ℝ => fun i => (xy i).2) :=
      Measurable.of_eval fun i => measurable_snd.comp (measurable_pi_apply i)
    exact (hf_meas.comp hproj1).mul (hg_meas.comp hproj2)
  have hc_meas : Measurable c := by
    refine Measurable.of_eval ?_
    intro i
    exact (BivariateGaussian.measurable_twoCoeffCoupling (α := α) (β := β)).comp (measurable_pi_apply i)
  -- Identify `H (eAssoc xyz)` with `k (c xyz)`.
  have hH_eq : ∀ xyz, H ((eAssoc n) xyz) = k (c xyz) := by
    intro xyz
    -- Everything is coordinatewise by definition.
    rfl

  -- The chain of identities:
  -- LHS: `gaussianMean` integral
  --   = triple-product integral (h_lhs, h_lhs')
  --   = integral on `γn3` (h_transport)
  --   = integral on `π(bivariateGaussian (αβ))` by `integral_map` + `gaussianPi3_map_twoCoeffCoupling`.
  have h_map :
      (γn3 n).map c = Measure.pi (fun _ : Fin n => bivariateGaussian (α * β)) :=
    gaussianPi3_map_twoCoeffCoupling (n := n) (α := α) (β := β) hα hβ
  have hCouple :
      (∫ xyz : Fin n → ℝ × (ℝ × ℝ), k (c xyz) ∂(γn3 n)) =
      ∫ xy : Fin n → ℝ × ℝ, k xy ∂(Measure.pi (fun _ : Fin n => bivariateGaussian (α * β))) := by
    -- change variables along `c`
    have hk_ae : AEStronglyMeasurable k (Measure.map c (γn3 n)) :=
      hk_meas.aestronglyMeasurable
    have hmap :=
      (MeasureTheory.integral_map (μ := γn3 n) (φ := c) (f := k)
        hc_meas.aemeasurable hk_ae)
    -- `integral_map` gives `∫ k d(map c μ) = ∫ k (c x) dμ`; we want the reverse direction.
    simpa [h_map] using hmap.symm

  have hCouple' :
      (∫ xyz : Fin n → ℝ × (ℝ × ℝ), k (c xyz) ∂(γn3 n)) =
        gaussianExpectation (n := n) (α * β) (fun x y => f x * g y) := by
    simpa [gaussianExpectation, k] using hCouple

  calc
    (∫ x : Fin n → ℝ,
        (∫ z₁ : Fin n → ℝ,
            f (fun i => α * x i + Real.sqrt (1 - α ^ 2) * z₁ i) ∂gaussianPi n) *
          (∫ z₂ : Fin n → ℝ,
            g (fun i => β * x i + Real.sqrt (1 - β ^ 2) * z₂ i) ∂gaussianPi n) ∂gaussianPi n)
        =
        ∫ xyz : Fin n → ℝ × (ℝ × ℝ), H ((eAssoc n) xyz) ∂(γn3 n) := by
          -- `h_lhs` then `h_lhs'` then transport by `eAssoc`.
          have :
              (∫ x : Fin n → ℝ, ∫ z : (Fin n → ℝ) × (Fin n → ℝ),
                f (fun i => α * x i + Real.sqrt (1 - α ^ 2) * z.1 i) *
                  g (fun i => β * x i + Real.sqrt (1 - β ^ 2) * z.2 i)
                ∂((gaussianPi n).prod (gaussianPi n)) ∂gaussianPi n) =
              ∫ p : (Fin n → ℝ) × ((Fin n → ℝ) × (Fin n → ℝ)), H p
                ∂((gaussianPi n).prod ((gaussianPi n).prod (gaussianPi n))) := by
            simpa [H] using h_lhs'
          -- Combine with `h_lhs` and transport.
          calc
            (∫ x : Fin n → ℝ,
                (∫ z₁ : Fin n → ℝ,
                    f (fun i => α * x i + Real.sqrt (1 - α ^ 2) * z₁ i) ∂gaussianPi n) *
                  (∫ z₂ : Fin n → ℝ,
                    g (fun i => β * x i + Real.sqrt (1 - β ^ 2) * z₂ i) ∂gaussianPi n) ∂gaussianPi n)
                =
                (∫ x : Fin n → ℝ, ∫ z : (Fin n → ℝ) × (Fin n → ℝ),
                    f (fun i => α * x i + Real.sqrt (1 - α ^ 2) * z.1 i) *
                      g (fun i => β * x i + Real.sqrt (1 - β ^ 2) * z.2 i)
                    ∂((gaussianPi n).prod (gaussianPi n)) ∂gaussianPi n) := h_lhs
            _ = ∫ p : (Fin n → ℝ) × ((Fin n → ℝ) × (Fin n → ℝ)), H p
                  ∂((gaussianPi n).prod ((gaussianPi n).prod (gaussianPi n))) := by
                  simpa using this
            _ = ∫ xyz : Fin n → ℝ × (ℝ × ℝ), H ((eAssoc n) xyz) ∂(γn3 n) := h_transport
    _ = ∫ xyz : Fin n → ℝ × (ℝ × ℝ), k (c xyz) ∂(γn3 n) := by
          refine MeasureTheory.integral_congr_ae ?_
          filter_upwards with xyz
          simpa using (hH_eq xyz)
    _ = gaussianExpectation (n := n) (α * β) (fun x y => f x * g y) := by
          simpa using hCouple'

end

end Gaussian
