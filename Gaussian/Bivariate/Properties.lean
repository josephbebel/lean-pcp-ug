import Gaussian.Bivariate.Basic
import Gaussian.Bivariate.BoundaryCorrelation
import Gaussian.Bivariate.LogConcavity
import Gaussian.Bivariate.Density.Differentiability
import Gaussian.Bivariate.Density.PartialDerivatives
import Gaussian.Bivariate.Plackett.PDE
import Gaussian.Bivariate.Density.QuadraticForm
import Gaussian.Bivariate.Density.AsymptoticDecay
import Gaussian.Bivariate.Density.PolynomialBounds
import Gaussian.Bivariate.Density.DerivativeBounds
import Gaussian.Bivariate.Plackett.Coupling
import Gaussian.Bivariate.Density.HasPDF
import Gaussian.Bivariate.Plackett.CDFIntegral
import Gaussian.Bivariate.Density.DerivativeIntegrand
import Gaussian.Bivariate.Density.IntegrabilityOnIic
import Gaussian.Bivariate.Plackett.FTC
import Gaussian.Bivariate.Density.DifferentiabilityRho
import Gaussian.Bivariate.Density.Schwarz
import Gaussian.Bivariate.Plackett.CornerValue
import Gaussian.Bivariate.Plackett.MixedPartialHelpers
import Gaussian.Bivariate.Plackett.XDerivIntegral
import Gaussian.Bivariate.Plackett.MixedPartialBound
import Gaussian.Bivariate.Plackett.InnerIntegralDeriv
import Gaussian.Bivariate.Density.XDerivativeBounds
import Gaussian.Bivariate.Plackett.OuterIntegralHelpers
import Gaussian.Bivariate.Plackett.OuterIntegralDeriv
import Gaussian.Bivariate.Plackett.Formula
import Gaussian.Bivariate.GCI.PlackettGap
import Gaussian.Bivariate.Marginal
import Gaussian.CDF.Interval

/-!
# Properties of the bivariate Gaussian

Concentration on the diagonal at `ρ = 1`, algebraic symmetries of the density, invariance of the
measure under `(x, y) ↦ (-x, -y)`, halfspace probabilities (`P[X ≤ a] = Φ(a)`,
`P[X > a] = 1 - Φ(a)` and the same for `Y` when `0 < ρ < 1`), the measure of a product set as a
pullback under the coupling `gaussianCoupling`, and the algebra behind the conditional mean and
variance of `Y` given `X`.
-/

open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory

variable {n r : ℕ}

/-! ### Boundary case ρ = 1 (diagonal concentration)

At ρ = 1, the coupling gives Y = X almost surely (perfect positive correlation).
This mirrors the ρ = -1 lemmas in `Gaussian.Bivariate.BoundaryCorrelation`. -/

/-- **Diagonal set**: the set of pairs (x, x). -/
def diag : Set (ℝ × ℝ) := {p | p.2 = p.1}

/-- The diagonal is measurable. -/
lemma measurableSet_diag : MeasurableSet diag := by
  simpa [diag] using measurableSet_eq_fun measurable_snd measurable_fst

/-- At `ρ = 1` the coupling gives `Y = X`, so `bivariateGaussian 1` assigns full mass to the
diagonal `{(x, x) | x ∈ ℝ}`. -/
lemma bivariateGaussian_one_diag :
    bivariateGaussian (1 : ℝ) diag = 1 := by
  have hmeas : Measurable (gaussianCoupling (1 : ℝ)) :=
    (gaussianCoupling (1 : ℝ)).measurable
  have h_pre : gaussianCoupling (1 : ℝ) ⁻¹' diag = Set.univ := by
    ext z
    rcases z with ⟨z₁, z₂⟩
    have h1 : (1 : ℝ) ^ 2 = 1 := by norm_num
    simp [diag, gaussianCoupling_apply]
  simp [bivariateGaussian, MeasureTheory.Measure.map_apply hmeas measurableSet_diag, h_pre]

/-- At `ρ = 1` the complement of the diagonal has measure zero, i.e. `Y = X` almost surely. -/
lemma bivariateGaussian_one_diag_compl :
    bivariateGaussian (1 : ℝ) diagᶜ = 0 := by
  have h_fin : bivariateGaussian (1 : ℝ) diag ≠ ⊤ := MeasureTheory.measure_ne_top _ _
  simpa [MeasureTheory.measure_univ, bivariateGaussian_one_diag]
    using (MeasureTheory.measure_compl measurableSet_diag h_fin)

/-- Under the `n`-fold product of `bivariateGaussian 1`, the set where `(xy i).2 = (xy i).1`
for every `i` has full measure. -/
lemma bivariateGaussian_one_pi_diag (n : ℕ) :
    MeasureTheory.Measure.pi (fun _ : Fin n => bivariateGaussian (1 : ℝ))
      (Set.univ.pi (fun _ : Fin n => diag)) = 1 := by
  rw [MeasureTheory.Measure.pi_pi]
  simp [bivariateGaussian_one_diag]

/-- Under the `n`-fold product of `bivariateGaussian 1`, the complement of the product diagonal
has measure zero: almost surely `(xy i).2 = (xy i).1` for all `i`. -/
lemma bivariateGaussian_one_pi_diag_compl (n : ℕ) :
    let μn := MeasureTheory.Measure.pi (fun _ : Fin n => bivariateGaussian (1 : ℝ))
    let D := Set.univ.pi (fun _ : Fin n => diag)
    μn Dᶜ = 0 := by
  intro μn D
  have hD_meas : MeasurableSet D := by
    simpa [D] using MeasurableSet.univ_pi (fun _ => measurableSet_diag)
  have hD : μn D = 1 := bivariateGaussian_one_pi_diag n
  have h_fin : μn D ≠ ⊤ := MeasureTheory.measure_ne_top _ _
  simpa [MeasureTheory.measure_univ, hD] using (MeasureTheory.measure_compl hD_meas h_fin)

/-! ### Symmetries of the density (algebraic)

The swap symmetry `bivariateGaussianPDF_symmetric` is in `Gaussian.Bivariate.Density.PDF`. -/

/-- **PDF is symmetric under simultaneous negation**: f(-x, -y; ρ) = f(x, y; ρ)

The density is invariant under the map (x, y) ↦ (-x, -y) because
(-x)² - 2ρ(-x)(-y) + (-y)² = x² - 2ρxy + y². -/
lemma bivariateGaussianPDF_negate_both (ρ x y : ℝ) :
    bivariateGaussianPDF ρ (-x) (-y) = bivariateGaussianPDF ρ x y := by
  unfold bivariateGaussianPDF
  have h : (-x)^2 - 2 * ρ * (-x) * (-y) + (-y)^2 = x^2 - 2 * ρ * x * y + y^2 := by ring
  rw [h]

/-- **PDF transforms under y-negation**: f(x, -y; ρ) = f(x, y; -ρ)

The map (x, y) ↦ (x, -y) transforms the correlation parameter ρ to -ρ.
This follows from: x² - 2ρx(-y) + (-y)² = x² + 2ρxy + y² = x² - 2(-ρ)xy + y². -/
lemma bivariateGaussianPDF_negate_y_rho (ρ x y : ℝ) :
    bivariateGaussianPDF ρ x (-y) = bivariateGaussianPDF (-ρ) x y := by
  unfold bivariateGaussianPDF
  have h1 : x^2 - 2 * ρ * x * (-y) + (-y)^2 = x^2 - 2 * (-ρ) * x * y + y^2 := by ring
  have h2 : (1 : ℝ) - ρ^2 = 1 - (-ρ)^2 := by ring
  rw [h1, h2]

/-- **PDF transforms under x-negation**: f(-x, y; ρ) = f(x, y; -ρ)

By symmetry with `bivariateGaussianPDF_negate_y_rho`. -/
lemma bivariateGaussianPDF_negate_x_rho (ρ x y : ℝ) :
    bivariateGaussianPDF ρ (-x) y = bivariateGaussianPDF (-ρ) x y := by
  rw [bivariateGaussianPDF_symmetric, bivariateGaussianPDF_negate_y_rho,
      bivariateGaussianPDF_symmetric]

/-! ### Negation symmetries of the measure -/

/-- The map `(x, y) ↦ (x, -y)`. -/
def negSnd : ℝ × ℝ → ℝ × ℝ := fun p => (p.1, -p.2)

/-- The map `(x, y) ↦ (-x, -y)`. -/
def negBoth : ℝ × ℝ → ℝ × ℝ := fun p => (-p.1, -p.2)

/-- `negSnd` is measurable. -/
lemma measurable_negSnd : Measurable negSnd := by
  unfold negSnd
  exact Measurable.prodMk measurable_fst measurable_snd.neg

/-- `negBoth` is measurable. -/
lemma measurable_negBoth : Measurable negBoth := by
  unfold negBoth
  exact Measurable.prodMk measurable_fst.neg measurable_snd.neg

/-- `negSnd` is an involution. -/
lemma negSnd_involutive : Function.Involutive negSnd := by
  intro p
  simp [negSnd]

/-- `negBoth` is an involution. -/
lemma negBoth_involutive : Function.Involutive negBoth := by
  intro p
  simp [negBoth]

/-- **Origin symmetry**: `(X, Y)` and `(-X, -Y)` have the same distribution under
`bivariateGaussian ρ`.

`negBoth` commutes with `gaussianCoupling ρ`, which is linear, and the product of two standard
Gaussians is invariant under `negBoth`. -/
lemma bivariateGaussian_map_negBoth (ρ : ℝ) :
    (bivariateGaussian ρ).map negBoth = bivariateGaussian ρ := by
  -- The standard Gaussian is symmetric under negation
  have h_gauss_neg : (ProbabilityTheory.gaussianReal 0 1).map Neg.neg =
      ProbabilityTheory.gaussianReal 0 1 := by
    rw [ProbabilityTheory.gaussianReal_map_neg]
    simp only [neg_zero]
  -- negBoth ∘ gaussianCoupling ρ = gaussianCoupling ρ ∘ negBoth
  have h_commute : negBoth ∘ gaussianCoupling ρ = gaussianCoupling ρ ∘ negBoth := by
    funext ⟨z₁, z₂⟩
    simp only [negBoth, gaussianCoupling_apply, Function.comp_apply]
    ext <;> simp [mul_comm, add_comm]
  -- (μ × μ).map negBoth = μ × μ
  have h_prod_neg : ((ProbabilityTheory.gaussianReal 0 1).prod
      (ProbabilityTheory.gaussianReal 0 1)).map negBoth =
      (ProbabilityTheory.gaussianReal 0 1).prod (ProbabilityTheory.gaussianReal 0 1) := by
    have h_eq : negBoth = Prod.map Neg.neg Neg.neg := by
      funext ⟨a, b⟩
      simp only [negBoth, Prod.map_apply]
    rw [h_eq]
    have hmpm := MeasureTheory.Measure.map_prod_map
      (ProbabilityTheory.gaussianReal 0 1) (ProbabilityTheory.gaussianReal 0 1)
      (measurable_neg (G := ℝ)) (measurable_neg (G := ℝ))
    simp only [h_gauss_neg] at hmpm
    exact hmpm.symm
  unfold bivariateGaussian
  rw [MeasureTheory.Measure.map_map measurable_negBoth (gaussianCoupling ρ).measurable]
  rw [h_commute]
  rw [← MeasureTheory.Measure.map_map (gaussianCoupling ρ).measurable measurable_negBoth]
  rw [h_prod_neg]

/-! ### Halfspace probabilities -/

/-- The first marginal: `P[X ∈ A]` is the standard Gaussian measure of `A`, for measurable `A`.
-/
lemma bivariateGaussian_fst_measure (ρ : ℝ) (A : Set ℝ) (hA : MeasurableSet A) :
    bivariateGaussian ρ (A ×ˢ (Set.univ : Set ℝ)) = ProbabilityTheory.gaussianReal 0 1 A := by
  have h_eq : A ×ˢ (Set.univ : Set ℝ) = Prod.fst ⁻¹' A := by
    ext ⟨x, y⟩
    simp only [Set.mem_prod, Set.mem_univ, and_true, Set.mem_preimage]
  rw [h_eq]
  rw [← MeasureTheory.Measure.fst_apply hA]
  rw [bivariateGaussian_fst_marginal]

/-- **P[X > a] = 1 - Φ(a)** under any bivariate Gaussian.

The first marginal is standard Gaussian, so P[X > a] equals the Gaussian tail. -/
lemma bivariateGaussian_halfspace_fst_Ioi (ρ a : ℝ) :
    (bivariateGaussian ρ).real (Set.Ioi a ×ˢ (Set.univ : Set ℝ)) = 1 - stdNormalCDF a := by
  have h_eq : Set.Ioi a ×ˢ (Set.univ : Set ℝ) = Prod.fst ⁻¹' Set.Ioi a := by
    ext ⟨x, y⟩
    simp only [Set.mem_prod, Set.mem_Ioi, Set.mem_univ, and_true, Set.mem_preimage]
  rw [MeasureTheory.Measure.real, h_eq]
  rw [← MeasureTheory.Measure.fst_apply measurableSet_Ioi]
  rw [bivariateGaussian_fst_marginal]
  rw [← MeasureTheory.Measure.real]
  exact stdNormalCDF_Ioi a

/-- **P[X ≤ a] = Φ(a)** under any bivariate Gaussian. -/
lemma bivariateGaussian_halfspace_fst_Iic (ρ a : ℝ) :
    (bivariateGaussian ρ).real (Set.Iic a ×ˢ (Set.univ : Set ℝ)) = stdNormalCDF a := by
  have h_eq : Set.Iic a ×ˢ (Set.univ : Set ℝ) = Prod.fst ⁻¹' Set.Iic a := by
    ext ⟨x, y⟩
    simp only [Set.mem_prod, Set.mem_Iic, Set.mem_univ, and_true, Set.mem_preimage]
  rw [MeasureTheory.Measure.real, h_eq]
  rw [← MeasureTheory.Measure.fst_apply measurableSet_Iic]
  rw [bivariateGaussian_fst_marginal]
  rw [← MeasureTheory.Measure.real, ← ProbabilityTheory.cdf_eq_real]
  rfl

/-- **P[Y > b] = 1 - Φ(b)** under bivariate Gaussian with 0 < ρ < 1.

The second marginal is also standard Gaussian. -/
lemma bivariateGaussian_halfspace_snd_Ioi (ρ b : ℝ) (hρ : 0 < ρ ∧ ρ < 1) :
    (bivariateGaussian ρ).real ((Set.univ : Set ℝ) ×ˢ Set.Ioi b) = 1 - stdNormalCDF b := by
  have h_eq : (Set.univ : Set ℝ) ×ˢ Set.Ioi b = Prod.snd ⁻¹' Set.Ioi b := by
    ext ⟨x, y⟩
    simp only [Set.mem_prod, Set.mem_univ, Set.mem_Ioi, true_and, Set.mem_preimage]
  rw [MeasureTheory.Measure.real, h_eq]
  rw [← MeasureTheory.Measure.snd_apply measurableSet_Ioi]
  rw [bivariateGaussian_snd_marginal ρ (by
    rw [abs_of_pos hρ.1]
    exact hρ.2.le)]
  rw [← MeasureTheory.Measure.real]
  exact stdNormalCDF_Ioi b

/-- **P[Y ≤ b] = Φ(b)** under bivariate Gaussian with 0 < ρ < 1. -/
lemma bivariateGaussian_halfspace_snd_Iic (ρ b : ℝ) (hρ : 0 < ρ ∧ ρ < 1) :
    (bivariateGaussian ρ).real ((Set.univ : Set ℝ) ×ˢ Set.Iic b) = stdNormalCDF b := by
  have h_eq : (Set.univ : Set ℝ) ×ˢ Set.Iic b = Prod.snd ⁻¹' Set.Iic b := by
    ext ⟨x, y⟩
    simp only [Set.mem_prod, Set.mem_univ, Set.mem_Iic, true_and, Set.mem_preimage]
  rw [MeasureTheory.Measure.real, h_eq]
  rw [← MeasureTheory.Measure.snd_apply measurableSet_Iic]
  rw [bivariateGaussian_snd_marginal ρ (by
    rw [abs_of_pos hρ.1]
    exact hρ.2.le)]
  rw [← MeasureTheory.Measure.real, ← ProbabilityTheory.cdf_eq_real]
  rfl

/-! ### Product sets and conditional moments -/

/-- For measurable `A` and `B`, `P[(X, Y) ∈ A × B]` is the measure, under the product of two
standard Gaussians, of the preimage of `A × B` under `gaussianCoupling ρ`. -/
lemma bivariateGaussian_prod_set (ρ : ℝ) (A B : Set ℝ) (hA : MeasurableSet A) (hB : MeasurableSet B) :
    bivariateGaussian ρ (A ×ˢ B) =
    (ProbabilityTheory.gaussianReal 0 1).prod (ProbabilityTheory.gaussianReal 0 1)
      (gaussianCoupling ρ ⁻¹' (A ×ˢ B)) := by
  unfold bivariateGaussian
  rw [MeasureTheory.Measure.map_apply (gaussianCoupling ρ).measurable (hA.prod hB)]

/-- The second coordinate of the coupling is `(gaussianCoupling ρ (x, z)).2 = ρx + √(1-ρ²) z`.
With `z` an independent standard Gaussian, this exhibits `E[Y | X = x] = ρx`. -/
lemma gaussianCoupling_conditional_mean (ρ x z : ℝ) :
    (gaussianCoupling ρ (x, z)).2 = ρ * x + Real.sqrt (1 - ρ^2) * z := by
  simp [gaussianCoupling_apply]

/-- `(√(1 - ρ²))² = 1 - ρ²` for `|ρ| < 1`.  In the coupling `Y = ρX + √(1-ρ²)Z` this is the
arithmetic behind `Var(Y | X) = 1 - ρ²`; the lemma itself involves no probability. -/
lemma conditionalVariance_eq (ρ : ℝ) (hρ : |ρ| < 1) : (Real.sqrt (1 - ρ^2))^2 = 1 - ρ^2 := by
  have h : 0 ≤ 1 - ρ^2 := by
    have hρ_sq : ρ^2 < 1 := by
      calc ρ^2 = |ρ|^2 := (sq_abs ρ).symm
        _ < 1^2 := sq_lt_sq' (by linarith [abs_nonneg ρ]) hρ
        _ = 1 := one_pow 2
    linarith
  exact Real.sq_sqrt h

end Gaussian
