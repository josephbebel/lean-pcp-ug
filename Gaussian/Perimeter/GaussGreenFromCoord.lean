import Gaussian.Perimeter.Basic
import Gaussian.Perimeter.CoordMeasure
import Gaussian.Perimeter.VectorMeasure.Coord
import Gaussian.Perimeter.VectorMeasure.Variation
import Gaussian.Perimeter.VectorMeasure.Polar
import Gaussian.Perimeter.VectorMeasure.VariationFiniteness
import ForMathlib.MeasureTheory.MeasureLeOfUnivLe
import ForMathlib.MeasureTheory.SignedMeasure.FromDensity
import Gaussian.Perimeter.VectorMeasure.WithDensityCoord
import ForMathlib.MeasureTheory.BoundedDensityIntegrable
import Gaussian.Perimeter.TestField.ToC1c
import Gaussian.Perimeter.TestField.Approx
import ForMathlib.MeasureTheory.SignedMeasure.C0Mul
import Gaussian.Perimeter.TestField.C0Embedding
import ForMathlib.Analysis.PiNormCoord
import ForMathlib.Analysis.SpecialFunctions.SqrtBounds
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Gauss–Green representation from coordinate signed measures

Let `A` be a measurable set of finite Gaussian perimeter, and suppose each coordinate functional
`φ ↦ coordDistDeriv A i φ` is represented by a regular measure `μᵢ ≤ Per_γ(A)` with a measurable
density bounded by one in absolute value. This module assembles these into a vector measure `D`,
takes its total variation as the boundary measure `μ`, and obtains from the polar decomposition
`D = μ.withDensityᵥ ν` a normal field `ν` with `‖ν‖₂ = 1` `μ`-a.e. that represents
`gaussianBoundaryFunctional A`
(`exists_gaussianPerimeterMeasure_and_normal_of_coord_signedMeasures`).
Duality and approximation by admissible test fields give the sharp bound
`μ s ≤ gaussianPerimeter A` for every measurable `s`
(`mu_univ_le_gaussianPerimeter_of_representation_of_ae_unitNormal`).
-/

namespace Gaussian
open ForMathlib

open scoped BigOperators
open Real _root_.MeasureTheory ProbabilityTheory

noncomputable section

variable {n : ℕ}

/-!
## Sharp domination of the boundary measure

Coordinatewise domination gives only `μ ≤ n · gaussianPerimeter A`. For the sharp bound
`μ ≤ gaussianPerimeter A` we use a normal `ν` with `l2Norm ν = 1` `μ`-a.e. (from the polar
decomposition, `VectorVariation.ae_l2Norm_eq_one_of_exists_withDensityᵥ_eq_totalVariation_l2Norm_le_one`)
and approximate `ν` in `L¹(μ)` by admissible test fields
(`GaussianTestField.exists_approx_l1_of_aestronglyMeasurable_l2Norm_le_one`).
-/

/-- Let `μ` be a finite regular measure and `ν` a field with `l2Norm (ν x) = 1` `μ`-a.e. such that
`gaussianBoundaryFunctional A F = ∫ ⟨ν, F⟩ dμ` for every test field `F`. If `A` has finite Gaussian
perimeter, then `μ univ ≤ gaussianPerimeter A`.

The proof approximates `ν` in `L¹(μ)` by a test field `F`, so that `∫ ⟨ν, F⟩ dμ ≥ μ univ - ε`,
and bounds the left side by the perimeter. -/
theorem mu_univ_le_gaussianPerimeter_of_representation_of_ae_unitNormal
    (A : Set (Fin n → ℝ))
    (hA : HasFiniteGaussianPerimeter (n := n) A)
    (μ : MeasureTheory.Measure (Fin n → ℝ))
    [MeasureTheory.IsFiniteMeasure μ] [μ.Regular]
    (ν : (Fin n → ℝ) → (Fin n → ℝ))
    (hRep :
      ∀ F : GaussianTestField n,
        gaussianBoundaryFunctional (n := n) (A := A)
            (F := (F : (Fin n → ℝ) → (Fin n → ℝ))) =
          ∫ x, (∑ i : Fin n, (ν x) i * (F x) i) ∂μ)
    (hν_meas : MeasureTheory.AEStronglyMeasurable ν μ)
    (hν_le : ∀ᵐ x ∂μ, l2Norm (n := n) (ν x) ≤ 1)
    (hν_unit : ∀ᵐ x ∂μ, l2Norm (n := n) (ν x) = 1)
    : μ Set.univ ≤ gaussianPerimeter (n := n) A := by
  classical
  have hperim_fin : gaussianPerimeter (n := n) A ≠ ⊤ := hA
  have hμ_fin : μ Set.univ ≠ ⊤ := by
    simp only [ne_eq, MeasureTheory.measure_ne_top, not_false_eq_true]

  have htoReal :
      (μ Set.univ).toReal ≤ (gaussianPerimeter (n := n) A).toReal := by
    -- Show `μ(univ).toReal ≤ perimeter.toReal + ε` for all `ε > 0`.
    refine le_of_forall_pos_le_add ?_
    intro ε hε
    -- Approximate `ν` by an admissible test field `F` in `L¹(μ)`.
    rcases
        GaussianTestField.exists_approx_l1_of_aestronglyMeasurable_l2Norm_le_one (n := n)
          (μ := μ) (ν := ν) hν_meas hν_le (ε := ε) hε with
      ⟨F, hFapprox⟩
    have hF_l2 : ∀ x, l2Norm (n := n) (F x) ≤ 1 := F.l2Norm_le_one

    -- Pointwise: `⟪ν, F⟫ ≥ 1 - ‖ν - F‖₂` on the unit-normal set.
    have hpoint :
        ∀ᵐ x ∂μ,
          (∑ i : Fin n, (ν x) i * (F x) i) ≥ (1 : ℝ) - l2Norm (n := n) (ν x - F x) := by
      filter_upwards [hν_unit, hν_le] with x hxUnit hxLe
      have hdot :
          (∑ i : Fin n, (ν x) i * (F x) i) =
            (∑ i : Fin n, (ν x) i * (ν x) i) - (∑ i : Fin n, (ν x) i * ((ν x - F x) i)) := by
        classical
        have hsub :
            (∑ i : Fin n, (ν x) i * ((ν x - F x) i)) =
              (∑ i : Fin n, (ν x) i * (ν x) i) - (∑ i : Fin n, (ν x) i * (F x) i) := by
          simp [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
        linarith
      have hνν : (∑ i : Fin n, (ν x) i * (ν x) i) = (l2Norm (n := n) (ν x)) ^ 2 := by
        have hS0 : 0 ≤ ∑ i : Fin n, (ν x i) ^ 2 := by
          exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
        calc
          (∑ i : Fin n, (ν x) i * (ν x) i) = ∑ i : Fin n, (ν x i) ^ 2 := by
            simp [pow_two]
          _ = (Real.sqrt (∑ i : Fin n, (ν x i) ^ 2)) ^ 2 := by
            have :
                (Real.sqrt (∑ i : Fin n, (ν x i) ^ 2)) ^ 2 = ∑ i : Fin n, (ν x i) ^ 2 := by
              simpa using (Real.sq_sqrt hS0)
            exact this.symm
          _ = (l2Norm (n := n) (ν x)) ^ 2 := by
            rfl
      have hcs :
          |∑ i : Fin n, (ν x) i * ((ν x - F x) i)| ≤ l2Norm (n := n) (ν x - F x) := by
        -- Cauchy–Schwarz: `|⟪ν, ν - F⟫| ≤ ‖ν‖₂ * ‖ν - F‖₂ = ‖ν - F‖₂`.
        have h :=
          Gaussian.BV.abs_sum_mul_le_l2Norm_mul_l2Norm (n := n) (v := ν x) (w := (ν x - F x))
        have hν1 : l2Norm (n := n) (ν x) = 1 := hxUnit
        simpa [hν1, mul_comm, mul_left_comm, mul_assoc] using
          (le_trans h (by
            have h0 : 0 ≤ l2Norm (n := n) (ν x - F x) := by simp [l2Norm]
            have : l2Norm (n := n) (ν x) * l2Norm (n := n) (ν x - F x) ≤
                (1 : ℝ) * l2Norm (n := n) (ν x - F x) := by
              simp [hν1]
            simpa using this))
      have hmain :
          (∑ i : Fin n, (ν x) i * (F x) i) ≥ (1 : ℝ) - l2Norm (n := n) (ν x - F x) := by
        -- `⟪ν,F⟫ = ⟪ν,ν⟫ - ⟪ν,ν-F⟫ ≥ 1 - |⟪ν,ν-F⟫|`, using `⟪ν,ν⟫ = 1`.
        have habs :
            -(l2Norm (n := n) (ν x - F x)) ≤
              -(∑ i : Fin n, (ν x) i * ((ν x - F x) i)) := by
          have := neg_le_neg (le_trans (le_abs_self _) hcs)
          simpa [neg_neg] using this
        have hνν1 : (∑ i : Fin n, (ν x) i * (ν x) i) = 1 := by
          have : (l2Norm (n := n) (ν x)) ^ 2 = 1 := by simp [hxUnit]
          have htmp : (∑ i : Fin n, (ν x) i * (ν x) i) = (l2Norm (n := n) (ν x)) ^ 2 := hνν
          exact htmp.trans (by simp [this])
        have : (∑ i : Fin n, (ν x) i * (F x) i) =
            1 - (∑ i : Fin n, (ν x) i * ((ν x - F x) i)) := by
          simpa [hνν1] using hdot
        have hle : (∑ i : Fin n, (ν x) i * ((ν x - F x) i)) ≤ l2Norm (n := n) (ν x - F x) := by
          exact (le_abs_self _).trans hcs
        linarith [this, hle]
      exact hmain

    have hInt :
        (∫ x, (∑ i : Fin n, (ν x) i * (F x) i) ∂μ) ≥
          (∫ x, (1 : ℝ) - l2Norm (n := n) (ν x - F x) ∂μ) := by
      -- Both sides are integrable: everything is bounded by constants on a finite measure.
      have hleft_int :
          MeasureTheory.Integrable (fun x => (∑ i : Fin n, (ν x) i * (F x) i)) μ := by
        have hmeas :
            MeasureTheory.AEStronglyMeasurable (fun x => (∑ i : Fin n, (ν x) i * (F x) i)) μ := by
          have hF_meas : MeasureTheory.AEStronglyMeasurable (fun x => F x) μ :=
            (F.contDiff.continuous.aestronglyMeasurable)
          classical
          refine Finset.induction_on (s := (Finset.univ : Finset (Fin n))) ?_ ?_
          · simpa using (MeasureTheory.aestronglyMeasurable_const : MeasureTheory.AEStronglyMeasurable (fun _x => (0 : ℝ)) μ)
          · intro i s hi hs
            have hterm :
                MeasureTheory.AEStronglyMeasurable (fun x => (ν x) i * (F x) i) μ := by
              have hνi :
                  MeasureTheory.AEStronglyMeasurable (fun x => (ν x) i) μ :=
                (continuous_apply i).comp_aestronglyMeasurable hν_meas
              have hFi :
                  MeasureTheory.AEStronglyMeasurable (fun x => (F x) i) μ :=
                (continuous_apply i).comp_aestronglyMeasurable hF_meas
              exact hνi.mul hFi
            have hsum :
                (fun x => ∑ j ∈ insert i s, (ν x) j * (F x) j) =
                  ((fun x => (ν x) i * (F x) i) +
                    fun x => ∑ j ∈ s, (ν x) j * (F x) j) := by
              funext x
              simp [Finset.sum_insert hi]
            rw [hsum]
            exact hterm.add hs
        have hbound : ∀ᵐ x ∂μ, |∑ i : Fin n, (ν x) i * (F x) i| ≤ (1 : ℝ) := by
          filter_upwards [hν_le] with x hx
          have h :=
            Gaussian.BV.abs_sum_mul_le_l2Norm_mul_l2Norm (n := n) (v := ν x) (w := F x)
          have hν0 : 0 ≤ l2Norm (n := n) (ν x) := by simp [l2Norm]
          have hF0 : 0 ≤ l2Norm (n := n) (F x) := by simp [l2Norm]
          have hmul :
              l2Norm (n := n) (ν x) * l2Norm (n := n) (F x) ≤ (1 : ℝ) := by
            calc
              l2Norm (n := n) (ν x) * l2Norm (n := n) (F x)
                  ≤ 1 * l2Norm (n := n) (F x) := by
                      gcongr
              _ ≤ 1 * 1 := by
                      gcongr
                      exact hF_l2 x
              _ = 1 := by ring
          exact (le_trans h hmul)
        exact MeasureTheory.integrable_of_ae_norm_le_const (μ := μ)
          (g := fun x => (∑ i : Fin n, (ν x) i * (F x) i)) (C := (1 : ℝ))
          (hg_meas := hmeas) (hg_bound := by
            filter_upwards [hbound] with x hx
            simpa [Real.norm_eq_abs] using hx)
      have hright_int :
          MeasureTheory.Integrable (fun x => (1 : ℝ) - l2Norm (n := n) (ν x - F x)) μ := by
        -- `l2Norm (ν - F) ≤ 2` a.e., so it is integrable on the finite measure `μ`.
        have hd_int : MeasureTheory.Integrable (fun x => l2Norm (n := n) (ν x - F x)) μ := by
          have hmeas :
              MeasureTheory.AEStronglyMeasurable (fun x => l2Norm (n := n) (ν x - F x)) μ := by
            have hF_meas : MeasureTheory.AEStronglyMeasurable (fun x => F x) μ :=
              (F.contDiff.continuous.aestronglyMeasurable)
            have hsub : MeasureTheory.AEStronglyMeasurable (fun x => ν x - F x) μ :=
              hν_meas.sub hF_meas
            simpa using (continuous_l2Norm (n := n)).comp_aestronglyMeasurable hsub
          have hbound : ∀ᵐ x ∂μ, ‖l2Norm (n := n) (ν x - F x)‖ ≤ (2 : ℝ) := by
            filter_upwards [hν_le] with x hxν
            have htri :=
              Gaussian.BV.l2Norm_add_le (n := n) (ν x) (-F x)
            have hF1 : l2Norm (n := n) (F x) ≤ 1 := hF_l2 x
            have : l2Norm (n := n) (ν x - F x) ≤ 2 := by
              have hFneg : l2Norm (n := n) (-F x) ≤ 1 := by
                simpa [l2Norm_neg] using hF1
              have : l2Norm (n := n) (ν x + -F x) ≤ 2 := by
                exact le_trans htri (by nlinarith [hxν, hFneg])
              simpa [sub_eq_add_neg] using this
            have h0 : 0 ≤ l2Norm (n := n) (ν x - F x) := by simp [l2Norm]
            simpa [Real.norm_eq_abs, abs_of_nonneg h0] using this
          exact MeasureTheory.integrable_of_ae_norm_le_const (μ := μ)
            (g := fun x => l2Norm (n := n) (ν x - F x)) (C := (2 : ℝ))
            (hg_meas := hmeas) (hg_bound := hbound)
        exact (MeasureTheory.integrable_const (1 : ℝ)).sub hd_int
      have hmono :
          (fun x => (1 : ℝ) - l2Norm (n := n) (ν x - F x)) ≤ᵐ[μ]
            fun x => (∑ i : Fin n, (ν x) i * (F x) i) := by
        filter_upwards [hpoint] with x hx
        exact hx
      have := MeasureTheory.integral_mono_ae hright_int hleft_int hmono
      simpa [ge_iff_le] using this

    have hboundary_lower :
        (μ Set.univ).toReal ≤
          gaussianBoundaryFunctional (n := n) (A := A)
              (F := (F : (Fin n → ℝ) → (Fin n → ℝ))) + ε := by
      have hRepF := hRep F
      have huniv : (∫ _x, (1 : ℝ) ∂μ) = (μ Set.univ).toReal := by
        simp [MeasureTheory.Measure.real]
      have hsub :
          (∫ x, (1 : ℝ) - l2Norm (n := n) (ν x - F x) ∂μ) =
            (μ Set.univ).toReal - (∫ x, l2Norm (n := n) (ν x - F x) ∂μ) := by
        have h1 : MeasureTheory.Integrable (fun _x : (Fin n → ℝ) => (1 : ℝ)) μ :=
          MeasureTheory.integrable_const (1 : ℝ)
        have hdiff : MeasureTheory.Integrable (fun x => l2Norm (n := n) (ν x - F x)) μ := by
          have hmeas :
              MeasureTheory.AEStronglyMeasurable (fun x => l2Norm (n := n) (ν x - F x)) μ := by
            have hF_meas : MeasureTheory.AEStronglyMeasurable (fun x => F x) μ :=
              (F.contDiff.continuous.aestronglyMeasurable)
            have hsub' : MeasureTheory.AEStronglyMeasurable (fun x => ν x - F x) μ :=
              hν_meas.sub hF_meas
            simpa using (continuous_l2Norm (n := n)).comp_aestronglyMeasurable hsub'
          have hbound : ∀ᵐ x ∂μ, ‖l2Norm (n := n) (ν x - F x)‖ ≤ (2 : ℝ) := by
            filter_upwards [hν_le] with x hxν
            have htri :=
              Gaussian.BV.l2Norm_add_le (n := n) (ν x) (-F x)
            have hF1 : l2Norm (n := n) (F x) ≤ 1 := hF_l2 x
            have : l2Norm (n := n) (ν x - F x) ≤ 2 := by
              have hFneg : l2Norm (n := n) (-F x) ≤ 1 := by
                simpa [l2Norm_neg] using hF1
              have : l2Norm (n := n) (ν x + -F x) ≤ 2 := by
                exact le_trans htri (by nlinarith [hxν, hFneg])
              simpa [sub_eq_add_neg] using this
            have h0 : 0 ≤ l2Norm (n := n) (ν x - F x) := by simp [l2Norm]
            simpa [Real.norm_eq_abs, abs_of_nonneg h0] using this
          exact MeasureTheory.integrable_of_ae_norm_le_const (μ := μ)
            (g := fun x => l2Norm (n := n) (ν x - F x)) (C := (2 : ℝ))
            (hg_meas := hmeas) (hg_bound := hbound)
        have := MeasureTheory.integral_sub h1 hdiff
        simpa [huniv, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using this
      -- `∫ ⟪ν,F⟫ ≥ ∫ (1 - ‖ν-F‖₂) = μ(univ) - ∫ ‖ν-F‖₂`.
      have hdot_ge :
          (∫ x, (∑ i : Fin n, (ν x) i * (F x) i) ∂μ) ≥
            (μ Set.univ).toReal - (∫ x, l2Norm (n := n) (ν x - F x) ∂μ) := by
        have := hInt
        linarith [hsub]
      -- `∫ ‖ν-F‖₂ ≤ ε` by the choice of `F`.
      have hdot_ge' :
          (∫ x, (∑ i : Fin n, (ν x) i * (F x) i) ∂μ) ≥ (μ Set.univ).toReal - ε := by
        have hnorm : (∫ x, l2Norm (n := n) (ν x - F x) ∂μ) ≤ ε := hFapprox
        linarith [hdot_ge, hnorm]
      -- By the representation `hRep`, the left side is the boundary functional of `F`.
      have : gaussianBoundaryFunctional (n := n) (A := A)
            (F := (F : (Fin n → ℝ) → (Fin n → ℝ))) ≥ (μ Set.univ).toReal - ε := by
        simpa [hRepF] using hdot_ge'
      linarith

    -- The boundary functional of `F` is at most the perimeter.
    have hboundary_upper :
        gaussianBoundaryFunctional (n := n) (A := A)
            (F := (F : (Fin n → ℝ) → (Fin n → ℝ))) ≤
          (gaussianPerimeter (n := n) A).toReal :=
      gaussianBoundaryFunctional_le_gaussianPerimeter_toReal (n := n) (A := A) F hperim_fin

    exact le_trans hboundary_lower (by linarith [hboundary_upper])

  exact (ENNReal.toReal_le_toReal hμ_fin hperim_fin).1 htoReal

namespace C1cField

/-!
## Coordinate scalar tests from a `C¹_c` vector field

The coordinate BV representation theorems are phrased for scalar tests `φ : C¹_c`; to apply them
to a vector field we take its components.
-/

/-- The `i`-th coordinate function of a compactly supported `C¹` vector field, viewed as a
compactly supported `C¹` scalar function. -/
def coordScalar (F : C1cField n) (i : Fin n) : C1cScalar n :=
  { toFun := fun x => (F x) i
    contDiff := by
      -- composition of `F : ℝⁿ → ℝⁿ` with the projection `π_i : ℝⁿ → ℝ`
      change ContDiff ℝ (1 : ℕ) ((fun y : Fin n → ℝ => y i) ∘ F.toFun)
      exact (contDiff_apply (𝕜 := ℝ) (F' := fun _ => ℝ) (n := (1 : ℕ)) i).comp F.contDiff
    hasCompactSupport := by
      -- `support (x ↦ (F x) i) ⊆ support F`
      refine F.hasCompactSupport.comp_left (g := fun y : Fin n → ℝ => y i) ?_
      simp only [Pi.zero_apply] }

@[simp] lemma coordScalar_apply (F : C1cField n) (i : Fin n) (x : Fin n → ℝ) :
    coordScalar (n := n) F i x = (F x) i := rfl

end C1cField

/-!
## Boundary functional as a sum of coordinate functionals
-/

lemma gaussianDiv_eq_sum_scalarToField_coordScalar
    (F : C1cField n) (x : Fin n → ℝ) :
    gaussianDiv (n := n) F x =
      ∑ i : Fin n, gaussianDiv (n := n) (scalarToField i (C1cField.coordScalar (n := n) F i)).toFun x := by
  classical
  -- First show the vector field decomposes as a sum of coordinate fields.
  have hsumField :
      (∑ i : Fin n, (scalarToField i (C1cField.coordScalar (n := n) F i)).toFun) = (F : _ ) := by
    funext y
    funext j
    -- Only the `i = j` term contributes.
    simp [scalarToField, C1cField.coordScalar]
  -- `gaussianDiv` is additive over finite sums of differentiable fields (induction on the
  -- finite set).
  have hsumDiv :
      gaussianDiv (n := n)
          (∑ i : Fin n, (scalarToField i (C1cField.coordScalar (n := n) F i)).toFun) x =
        ∑ i : Fin n, gaussianDiv (n := n) (scalarToField i (C1cField.coordScalar (n := n) F i)).toFun x := by
    classical
    simpa using
      (by
        classical
        refine Finset.induction_on (s := (Finset.univ : Finset (Fin n))) ?_ ?_
        · -- the empty sum
          change gaussianDiv (n := n) (fun _x => 0) x = 0
          exact gaussianDiv_zero (n := n) (x := x)
        · intro a s ha hs
          have hFa : DifferentiableAt ℝ
              (scalarToField a (C1cField.coordScalar (n := n) F a)).toFun x := by
            exact
              (scalarToField a (C1cField.coordScalar (n := n) F a)).contDiff.differentiable (by simp)
                |>.differentiableAt
          have hFs : DifferentiableAt ℝ
              (∑ i ∈ s, (scalarToField i (C1cField.coordScalar (n := n) F i)).toFun) x := by
            refine Finset.induction_on (s := s) ?_ ?_
            · simp only [Finset.sum_empty, differentiableAt_zero]
            · intro b s hb hsDiff
              have hbDiff : DifferentiableAt ℝ
                  (scalarToField b (C1cField.coordScalar (n := n) F b)).toFun x := by
                exact
                  (scalarToField b (C1cField.coordScalar (n := n) F b)).contDiff.differentiable (by simp)
                    |>.differentiableAt
              simpa [Finset.sum_insert hb, add_assoc, add_left_comm, add_comm] using hbDiff.add hsDiff
          have hadd :
              gaussianDiv (n := n)
                  ((scalarToField a (C1cField.coordScalar (n := n) F a)).toFun +
                    ∑ i ∈ s, (scalarToField i (C1cField.coordScalar (n := n) F i)).toFun) x =
                gaussianDiv (n := n) (scalarToField a (C1cField.coordScalar (n := n) F a)).toFun x +
                  gaussianDiv (n := n)
                    (∑ i ∈ s, (scalarToField i (C1cField.coordScalar (n := n) F i)).toFun) x := by
            simpa using
              (gaussianDiv_add (n := n)
                (F := (scalarToField a (C1cField.coordScalar (n := n) F a)).toFun)
                (G := ∑ i ∈ s, (scalarToField i (C1cField.coordScalar (n := n) F i)).toFun)
                (x := x) hFa hFs)
          have hs' :
              gaussianDiv (n := n)
                  (∑ i ∈ s, (scalarToField i (C1cField.coordScalar (n := n) F i)).toFun) x =
                ∑ i ∈ s,
                  gaussianDiv (n := n) (scalarToField i (C1cField.coordScalar (n := n) F i)).toFun x := by
            simpa using hs
          simp [Finset.sum_insert ha, hadd, hs'])
  calc
    gaussianDiv (n := n) (F : _ ) x =
        gaussianDiv (n := n)
          (∑ i : Fin n, (scalarToField i (C1cField.coordScalar (n := n) F i)).toFun) x := by
          simpa using congrArg (fun H => gaussianDiv (n := n) H x) hsumField.symm
    _ = ∑ i : Fin n, gaussianDiv (n := n) (scalarToField i (C1cField.coordScalar (n := n) F i)).toFun x := hsumDiv

/-- The boundary functional of a `C¹_c` field is the sum of the coordinate functionals of its
components: `∫ 1_A · div_γ F dγ = ∑ᵢ coordDistDeriv A i Fᵢ`. -/
lemma gaussianBoundaryFunctional_eq_sum_coordDistDeriv
    (A : Set (Fin n → ℝ)) (hA_meas : MeasurableSet A) (F : C1cField n) :
    gaussianBoundaryFunctional (n := n) (A := A) (F := F.toFun) =
      ∑ i : Fin n, coordDistDeriv (n := n) (A := A) i (C1cField.coordScalar (n := n) F i) := by
  classical
  -- Expand the boundary functional and use `gaussianDiv_eq_sum_scalarToField_coordScalar`.
  have hpoint :
      (fun x : Fin n → ℝ =>
          (A.indicator (fun _ : Fin n → ℝ => (1 : ℝ)) x) * gaussianDiv (n := n) F.toFun x) =
        fun x : Fin n → ℝ =>
          ∑ i : Fin n,
            (A.indicator (fun _ : Fin n → ℝ => (1 : ℝ)) x) *
              gaussianDiv (n := n) (scalarToField i (C1cField.coordScalar (n := n) F i)).toFun x := by
    funext x
    simp [gaussianDiv_eq_sum_scalarToField_coordScalar (n := n) F x, Finset.mul_sum]
  -- Each summand is integrable (it is the integrand of `coordDistDeriv`).
  have hint :
      ∀ i : Fin n,
        MeasureTheory.Integrable
          (fun x : Fin n → ℝ =>
            (A.indicator (fun _ : Fin n → ℝ => (1 : ℝ)) x) *
              gaussianDiv (n := n) (scalarToField i (C1cField.coordScalar (n := n) F i)).toFun x)
          (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) := by
    intro i
    simpa [coordDistDeriv] using
      (integrable_coordDistDeriv_integrand (n := n) (A := A) (i := i)
        (φ := C1cField.coordScalar (n := n) F i) hA_meas)
  -- Integrate, then exchange integral and finite sum.
  classical
  have hsum :
      (∫ x : Fin n → ℝ,
          ∑ i : Fin n,
            (A.indicator (fun _ : Fin n → ℝ => (1 : ℝ)) x) *
              gaussianDiv (n := n) (scalarToField i (C1cField.coordScalar (n := n) F i)).toFun x ∂
            (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1))) =
        ∑ i : Fin n,
          ∫ x : Fin n → ℝ,
            (A.indicator (fun _ : Fin n → ℝ => (1 : ℝ)) x) *
              gaussianDiv (n := n) (scalarToField i (C1cField.coordScalar (n := n) F i)).toFun x ∂
              (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) := by
    simpa using
      (MeasureTheory.integral_finsetSum (s := (Finset.univ : Finset (Fin n)))
        (f := fun i x =>
          (A.indicator (fun _ : Fin n → ℝ => (1 : ℝ)) x) *
            gaussianDiv (n := n) (scalarToField i (C1cField.coordScalar (n := n) F i)).toFun x)
        (μ := (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)))
        (by intro i hi; simpa using hint i))
  simp [gaussianBoundaryFunctional, coordDistDeriv, hpoint, hsum]

/-- Gauss–Green representation from coordinate data. Let `A` be measurable with finite Gaussian
perimeter, and suppose that for each coordinate `i` there are a regular measure `μᵢ` with
`μᵢ s ≤ Per_γ(A)` on measurable sets and an a.e.-strongly measurable density `gᵢ` with `|gᵢ| ≤ 1`
a.e. such that `coordDistDeriv A i φ = ∫ φ gᵢ dμᵢ` for all scalar tests `φ`. Then there are a
measure `μ` and an a.e.-strongly measurable field `ν` with `‖ν‖₂ ≤ 1` `μ`-a.e. such that
`gaussianBoundaryFunctional A F = ∫ ⟨ν, F⟩ dμ` for every test field `F` and
`μ s ≤ Per_γ(A)` for every measurable `s`. -/
theorem exists_gaussianPerimeterMeasure_and_normal_of_coord_signedMeasures
    (A : Set (Fin n → ℝ))
    (hA_meas : MeasurableSet A)
    (hA : HasFiniteGaussianPerimeter (n := n) A)
    (hcoord :
      ∀ i : Fin n,
        ∃ (μ : MeasureTheory.Measure (Fin n → ℝ)) (g : (Fin n → ℝ) → ℝ),
          (∀ φ : C1cScalar n,
              coordDistDeriv (n := n) (A := A) i φ =
                ∫ x : Fin n → ℝ, (φ x) * (g x) ∂μ) ∧
            (∀ᵐ x ∂μ, |g x| ≤ 1) ∧
            MeasureTheory.AEStronglyMeasurable g μ ∧
            MeasureTheory.Measure.Regular μ ∧
            (∀ s : Set (Fin n → ℝ), MeasurableSet s → μ s ≤ gaussianPerimeter (n := n) A)) :
    ∃ (μ : MeasureTheory.Measure (Fin n → ℝ)) (ν : (Fin n → ℝ) → (Fin n → ℝ)),
      (∀ F : GaussianTestField n,
          gaussianBoundaryFunctional (n := n) (A := A)
              (F := (F : (Fin n → ℝ) → (Fin n → ℝ))) =
            ∫ x, (∑ i : Fin n, (ν x) i * (F x) i) ∂μ) ∧
        MeasureTheory.AEStronglyMeasurable ν μ ∧
        (∀ᵐ x ∂μ, l2Norm (n := n) (ν x) ≤ 1) ∧
        (∀ s : Set (Fin n → ℝ), MeasurableSet s → μ s ≤ gaussianPerimeter (n := n) A) := by
  -- Form coordinate signed measures, assemble the vector measure `D`, and use its total
  -- variation as `μ`. The polar decomposition of `D` gives the normal field `ν`;
  -- the representation follows by integrating the coordinate identities termwise.
  classical
  choose μCoord gCoord hCoordInt hCoordAbs hCoordMeas hCoordReg hCoordLe using hcoord

  -- Each coordinate dominating measure is finite, since it is dominated by the (finite) perimeter.
  have hμCoordFinite : ∀ i : Fin n, μCoord i Set.univ ≠ ⊤ := by
    intro i
    have hle := hCoordLe i Set.univ MeasurableSet.univ
    exact ne_top_of_le_ne_top hA hle

  have hCoordIntegrable : ∀ i : Fin n, MeasureTheory.Integrable (gCoord i) (μCoord i) := by
    intro i
    classical
    let : MeasureTheory.IsFiniteMeasure (μCoord i) :=
      ⟨by simpa [lt_top_iff_ne_top] using hμCoordFinite i⟩
    exact
      MeasureTheory.integrable_of_ae_abs_le_const (μ := μCoord i) (g := gCoord i) (C := (1 : ℝ))
        (hg_meas := hCoordMeas i) (hg_bound := (by simpa using hCoordAbs i))

  -- A candidate signed measure for each coordinate: `sᵢ(t) = ∫ₜ gᵢ dμᵢ`.
  let sCoordSM : Fin n → MeasureTheory.SignedMeasure (Fin n → ℝ) :=
    fun i => SignedMeasure.ofMeasureDensity (μCoord i) (gCoord i)

  -- Assemble the vector-valued vector measure `Dχ_A` from the coordinate signed measures.
  let D : MeasureTheory.VectorMeasure (Fin n → ℝ) (Fin n → ℝ) :=
    VectorMeasure.ofCoordSignedMeasures (n := n) sCoordSM

  -- Candidate dominating measure `μ := |D|`.
  let μ : MeasureTheory.Measure (Fin n → ℝ) :=
    VectorVariation.totalVariation (α := (Fin n → ℝ)) (n := n) D

  -- The Radon–Nikodym polar decomposition requires `μ` to be finite. Coordinate domination
  -- gives finiteness before constructing the normal field; the sharp bound is proved at the end.
  have hμFinite : μ Set.univ ≠ ⊤ := by
    classical
    have hcoord_abs :
        ∀ i : Fin n, ∀ s : Set (Fin n → ℝ), MeasurableSet s →
          ENNReal.ofReal |sCoordSM i s| ≤ μCoord i s := by
      intro i s hs
      have habs_le_tv :
          ENNReal.ofReal |(sCoordSM i) s| ≤ (sCoordSM i).totalVariation s := by
        simpa using (ForMathlib.SignedMeasure.ofReal_abs_apply_le_totalVariation (s := sCoordSM i) hs)
      have htv_le :
          (sCoordSM i).totalVariation ≤ μCoord i := by
        let : MeasureTheory.IsFiniteMeasure (μCoord i) :=
          ⟨by simpa [lt_top_iff_ne_top] using hμCoordFinite i⟩
        simpa [sCoordSM, SignedMeasure.ofMeasureDensity] using
          (ForMathlib.SignedMeasure.totalVariation_ofMeasureDensity_le (μ := μCoord i)
            (g := gCoord i) (hg := hCoordIntegrable i) (habs := (by simpa using hCoordAbs i)))
      exact habs_le_tv.trans (by simpa using htv_le s)

    simpa [μ, D] using
      (Gaussian.VectorVariation.totalVariation_univ_ne_top_of_coord_dom (n := n)
        (sCoordSM := sCoordSM) (μCoord := μCoord) hcoord_abs hμCoordFinite)
  let : MeasureTheory.IsFiniteMeasure μ :=
    ⟨by simpa [lt_top_iff_ne_top] using hμFinite⟩

  -- Define the normal `ν` via the ℓ2-polar decomposition `D = μ.withDensityᵥ ν` with `l2Norm ≤ 1`.
  let ν : (Fin n → ℝ) → (Fin n → ℝ) :=
    Classical.choose
      (VectorVariation.exists_withDensityᵥ_eq_totalVariation_l2Norm_le_one (n := n) (v := D))
  have hν_spec :
      MeasureTheory.AEStronglyMeasurable ν μ ∧
        (∀ᵐ x ∂μ, l2Norm (n := n) (ν x) ≤ 1) ∧
        μ.withDensityᵥ ν = D := by
    simpa [μ, ν] using
      (Classical.choose_spec
        (VectorVariation.exists_withDensityᵥ_eq_totalVariation_l2Norm_le_one (n := n) (v := D)))
  have hν_meas : MeasureTheory.AEStronglyMeasurable ν μ := hν_spec.1
  have hν_l2 : ∀ᵐ x ∂μ, l2Norm (n := n) (ν x) ≤ 1 := hν_spec.2.1
  have hD : μ.withDensityᵥ ν = D := hν_spec.2.2
  have hν_norm : ∀ᵐ x ∂μ, ‖ν x‖ ≤ 1 := by
    -- `‖ν x‖∞ ≤ ‖ν x‖₂ ≤ 1`.
    filter_upwards [hν_l2] with x hx
    have hcoord : ∀ i : Fin n, |(ν x) i| ≤ l2Norm (n := n) (ν x) := fun i =>
      abs_coord_le_l2Norm (n := n) (v := ν x) i
    have hsupi : ‖ν x‖ ≤ l2Norm (n := n) (ν x) := by
      classical
      have h0 : 0 ≤ l2Norm (n := n) (ν x) := by simp [l2Norm]
      refine (pi_norm_le_iff_of_nonneg (r := l2Norm (n := n) (ν x)) h0).2 ?_
      intro i
      simpa [Real.norm_eq_abs] using hcoord i
    exact hsupi.trans hx

  have hν_unit : ∀ᵐ x ∂μ, l2Norm (n := n) (ν x) = 1 := by
    simpa [μ, ν] using
      (VectorVariation.ae_l2Norm_eq_one_of_exists_withDensityᵥ_eq_totalVariation_l2Norm_le_one
        (n := n) (v := D))

  have hRep :
      ∀ F : GaussianTestField n,
        gaussianBoundaryFunctional (n := n) (A := A)
            (F := (F : (Fin n → ℝ) → (Fin n → ℝ))) =
          ∫ x, (∑ i : Fin n, (ν x) i * (F x) i) ∂μ := by
    intro F
    classical
    -- We take coordinates of the identity `μ.withDensityᵥ ν = D`.
    have hν_int : MeasureTheory.Integrable ν μ :=
      ForMathlib.MeasureTheory.integrable_of_ae_norm_le_const (μ := μ) (g := ν) (C := (1 : ℝ))
        hν_meas (by simpa using hν_norm)
    -- Coordinates of `D` are the original coordinate signed measures `sCoordSM`.
    have hcoordD : ∀ i : Fin n, VectorVariation.coordSignedMeasure (n := n) D i = sCoordSM i := by
      intro i
      simp [D]
    -- Coordinates of `μ.withDensityᵥ ν` are `μ.withDensityᵥ (ν · i)`.
    have hcoordWith : ∀ i : Fin n,
        VectorVariation.coordSignedMeasure (n := n) (μ.withDensityᵥ ν) i =
          SignedMeasure.ofMeasureDensity μ (fun x => ν x i) := by
      intro i
      simpa using (VectorVariation.coordSignedMeasure_withDensityᵥ_eq (n := n) (μ := μ) hν_int i)
    -- hence `sCoordSM i` has density `ν_i` with respect to `μ`
    have hsCoordSM :
        ∀ i : Fin n, sCoordSM i = SignedMeasure.ofMeasureDensity μ (fun x => ν x i) := by
      intro i
      have hcoordEq :
          VectorVariation.coordSignedMeasure (n := n) (μ.withDensityᵥ ν) i =
            VectorVariation.coordSignedMeasure (n := n) D i := by
        have := congrArg (fun v => VectorVariation.coordSignedMeasure (n := n) v i) hD
        simpa [μ] using this
      have : VectorVariation.coordSignedMeasure (n := n) (μ.withDensityᵥ ν) i = sCoordSM i := by
        calc
          VectorVariation.coordSignedMeasure (n := n) (μ.withDensityᵥ ν) i =
              VectorVariation.coordSignedMeasure (n := n) D i := hcoordEq
          _ = sCoordSM i := by simpa using hcoordD i
      simpa [hcoordWith i] using this.symm

    -- Reduce the boundary functional of a test field to the sum of coordinate functionals.
    have hsumCoord :
        gaussianBoundaryFunctional (n := n) (A := A) (F := (F : (Fin n → ℝ) → (Fin n → ℝ))) =
          ∑ i : Fin n, coordDistDeriv (n := n) (A := A) i
            (C1cField.coordScalar (n := n) (GaussianTestField.toC1cField (n := n) F) i) := by
      -- `GaussianTestField.toC1cField` forgets only the bound, so it is safe to rewrite.
      simpa [coordDistDeriv, GaussianTestField.toC1cField] using
        (gaussianBoundaryFunctional_eq_sum_coordDistDeriv (n := n) (A := A) hA_meas
          (F := GaussianTestField.toC1cField (n := n) F))

    -- Identify each coordinate functional with integration against `sCoordSM i`,
    -- then use `hsCoordSM` to express it against the common measure `μ`.
    -- Measurable representatives let the signed `C₀` integral identity apply
    -- to the a.e. strongly measurable densities.
    have hcoordTerm :
        ∀ i : Fin n,
          coordDistDeriv (n := n) (A := A) i
              (C1cField.coordScalar (n := n) (GaussianTestField.toC1cField (n := n) F) i) =
            ∫ x, (ν x i) * (F x i) ∂μ := by
      intro i
      classical
      let : MeasureTheory.IsFiniteMeasure (μCoord i) :=
        ⟨by simpa [lt_top_iff_ne_top] using hμCoordFinite i⟩
      let φ : C1cScalar n :=
        C1cField.coordScalar (n := n) (GaussianTestField.toC1cField (n := n) F) i

      have hgi_mk_ae :
          gCoord i =ᵐ[μCoord i] (hCoordMeas i).mk (gCoord i) :=
        (hCoordMeas i).ae_eq_mk
      have hgi1_mk :
          ∀ᵐ x ∂μCoord i, |(hCoordMeas i).mk (gCoord i) x| ≤ (1 : ℝ) := by
        filter_upwards [hCoordAbs i, hgi_mk_ae] with x hx1 hxEq
        simpa [hxEq] using hx1
      have hgi_int :
          ∫ x : Fin n → ℝ, (φ x) * (gCoord i x) ∂(μCoord i) =
            ∫ x : Fin n → ℝ, (φ x) * ((hCoordMeas i).mk (gCoord i) x) ∂(μCoord i) := by
        refine MeasureTheory.integral_congr_ae ?_
        filter_upwards [hgi_mk_ae] with x hxEq
        simp [hxEq]

      have hmul_coord :
          (SignedMeasure.c0IntegralCLM_mul (μ := μCoord i) (g := (hCoordMeas i).mk (gCoord i))
              (hCoordMeas i).measurable_mk hgi1_mk)
              (C1cScalar.toC0 (n := n) φ)
            = ∫ x : Fin n → ℝ, ((hCoordMeas i).mk (gCoord i) x) * (φ x) ∂(μCoord i) := by
        simp [SignedMeasure.c0IntegralCLM_mul]

      -- Identify `coordDistDeriv` with `c0SignedIntegralCLM` of the coordinate signed measure.
      have hbridge_coord :
          coordDistDeriv (n := n) (A := A) i φ =
            (SignedMeasure.c0SignedIntegralCLM (sCoordSM i)) (C1cScalar.toC0 (n := n) φ) := by
        have h0 : coordDistDeriv (n := n) (A := A) i φ =
            ∫ x : Fin n → ℝ, (φ x) * (gCoord i x) ∂(μCoord i) := by
          simpa [φ] using (hCoordInt i φ)
        have hclm :
            SignedMeasure.c0SignedIntegralCLM (sCoordSM i) =
              SignedMeasure.c0IntegralCLM_mul (μ := μCoord i) (g := (hCoordMeas i).mk (gCoord i))
                (hCoordMeas i).measurable_mk hgi1_mk := by
          simpa [sCoordSM, SignedMeasure.ofMeasureDensity] using
            (ForMathlib.SignedMeasure.c0SignedIntegralCLM_ofMeasureDensity_eq_c0IntegralCLM_mul_of_aestronglyMeasurable
              (X := (Fin n → ℝ)) (μ := μCoord i) (g := gCoord i) (hg_meas := hCoordMeas i)
              (hg1 := by simpa using hCoordAbs i))
        calc
          coordDistDeriv (n := n) (A := A) i φ
              = ∫ x : Fin n → ℝ, (φ x) * (gCoord i x) ∂(μCoord i) := h0
          _ = ∫ x : Fin n → ℝ, (φ x) * ((hCoordMeas i).mk (gCoord i) x) ∂(μCoord i) := hgi_int
          _ = ∫ x : Fin n → ℝ, ((hCoordMeas i).mk (gCoord i) x) * (φ x) ∂(μCoord i) := by
                simp [mul_comm]
          _ =
              (SignedMeasure.c0IntegralCLM_mul (μ := μCoord i) (g := (hCoordMeas i).mk (gCoord i))
                (hCoordMeas i).measurable_mk hgi1_mk)
                (C1cScalar.toC0 (n := n) φ) := by
                simp [hmul_coord]
          _ =
              (SignedMeasure.c0SignedIntegralCLM (sCoordSM i)) (C1cScalar.toC0 (n := n) φ) := by
                have := congrArg (fun Λ => Λ (C1cScalar.toC0 (n := n) φ)) hclm
                simpa using this.symm

      -- pass from `sCoordSM i` to `μ` with the density `ν_i`
      have hνi_meas :
          MeasureTheory.AEStronglyMeasurable (fun x => ν x i) μ :=
        ForMathlib.aestronglyMeasurable_pi_apply (hv := hν_meas) i
      have hνi1 :
          ∀ᵐ x ∂μ, |(fun x => ν x i) x| ≤ (1 : ℝ) := by
        filter_upwards [hν_norm] with x hx
        have hcoord : |ν x i| ≤ ‖ν x‖ := ForMathlib.abs_coord_le_norm (v := ν x) i
        exact le_trans hcoord hx
      have hνi_mk_ae :
          (fun x => ν x i) =ᵐ[μ] hνi_meas.mk (fun x => ν x i) :=
        hνi_meas.ae_eq_mk
      have hνi1_mk :
          ∀ᵐ x ∂μ, |(hνi_meas.mk (fun x => ν x i) x)| ≤ (1 : ℝ) := by
        filter_upwards [hνi1, hνi_mk_ae] with x hx1 hxEq
        simpa [hxEq] using hx1

      have hmul_ν :
          (SignedMeasure.c0IntegralCLM_mul (μ := μ) (g := hνi_meas.mk (fun x => ν x i))
              hνi_meas.measurable_mk hνi1_mk)
              (C1cScalar.toC0 (n := n) φ)
            = ∫ x : Fin n → ℝ, (hνi_meas.mk (fun x => ν x i) x) * (φ x) ∂μ := by
        simp [SignedMeasure.c0IntegralCLM_mul]

      have hclm_ν :
          SignedMeasure.c0SignedIntegralCLM (SignedMeasure.ofMeasureDensity μ (fun x => ν x i)) =
            SignedMeasure.c0IntegralCLM_mul (μ := μ) (g := hνi_meas.mk (fun x => ν x i))
              hνi_meas.measurable_mk hνi1_mk := by
        simpa [SignedMeasure.ofMeasureDensity] using
          (ForMathlib.SignedMeasure.c0SignedIntegralCLM_ofMeasureDensity_eq_c0IntegralCLM_mul_of_aestronglyMeasurable
            (X := (Fin n → ℝ)) (μ := μ) (g := fun x => ν x i) (hg_meas := hνi_meas) (hg1 := hνi1))

      have hν_int :
          (SignedMeasure.c0SignedIntegralCLM (SignedMeasure.ofMeasureDensity μ (fun x => ν x i)))
              (C1cScalar.toC0 (n := n) φ) =
            ∫ x : Fin n → ℝ, (ν x i) * (φ x) ∂μ := by
        calc
          (SignedMeasure.c0SignedIntegralCLM (SignedMeasure.ofMeasureDensity μ (fun x => ν x i)))
              (C1cScalar.toC0 (n := n) φ)
              =
              (SignedMeasure.c0IntegralCLM_mul (μ := μ) (g := hνi_meas.mk (fun x => ν x i))
                hνi_meas.measurable_mk hνi1_mk) (C1cScalar.toC0 (n := n) φ) := by
                simp [hclm_ν]
          _ = ∫ x : Fin n → ℝ, (hνi_meas.mk (fun x => ν x i) x) * (φ x) ∂μ := hmul_ν
          _ = ∫ x : Fin n → ℝ, (ν x i) * (φ x) ∂μ := by
                refine MeasureTheory.integral_congr_ae ?_
                filter_upwards [hνi_mk_ae] with x hxEq
                simp [hxEq]

      have hφ : (fun x => φ x) = fun x => F x i := by
        rfl
      calc
        coordDistDeriv (n := n) (A := A) i φ
            = (SignedMeasure.c0SignedIntegralCLM (sCoordSM i)) (C1cScalar.toC0 (n := n) φ) := by
                simpa using hbridge_coord
        _ = (SignedMeasure.c0SignedIntegralCLM (SignedMeasure.ofMeasureDensity μ (fun x => ν x i)))
              (C1cScalar.toC0 (n := n) φ) := by
              simp [hsCoordSM i]
        _ = ∫ x : Fin n → ℝ, (ν x i) * (φ x) ∂μ := hν_int
        _ = ∫ x : Fin n → ℝ, (ν x i) * (F x i) ∂μ := by
              simp [φ, GaussianTestField.toC1cField, C1cField.coordScalar]

    -- Sum over coordinates.
    have hsum :
        gaussianBoundaryFunctional (n := n) (A := A) (F := (F : (Fin n → ℝ) → (Fin n → ℝ))) =
          ∑ i : Fin n, ∫ x, (ν x i) * (F x i) ∂μ := by
      classical
      have : gaussianBoundaryFunctional (n := n) (A := A) (F := (F : (Fin n → ℝ) → (Fin n → ℝ))) =
          ∑ i : Fin n,
            coordDistDeriv (n := n) (A := A) i
              (C1cField.coordScalar (n := n) (GaussianTestField.toC1cField (n := n) F) i) := by
        simp [hsumCoord]
      refine this.trans ?_
      refine Finset.sum_congr rfl ?_
      intro i hi
      simpa using (hcoordTerm i)

    -- Exchange the finite sum and the integral.
    have hint :
        (∑ i : Fin n, ∫ x, (ν x i) * (F x i) ∂μ) =
          ∫ x, (∑ i : Fin n, (ν x i) * (F x i)) ∂μ := by
      classical
      -- integrability of each term: `|(ν_i) * (F_i)| ≤ 1` a.e. and `μ` is finite.
      have hInt :
          ∀ i : Fin n, MeasureTheory.Integrable (fun x : Fin n → ℝ => (ν x i) * (F x i)) μ := by
        intro i
        have hmeasνi :
            MeasureTheory.AEStronglyMeasurable (fun x => ν x i) μ :=
          ForMathlib.aestronglyMeasurable_pi_apply (hv := hν_meas) i
        have hmeasFi :
            MeasureTheory.AEStronglyMeasurable (fun x => F x i) μ := by
          have hcont : Continuous fun x : Fin n → ℝ => F x i := (continuous_apply i).comp F.contDiff.continuous
          exact hcont.aestronglyMeasurable
        have hmeas :
            MeasureTheory.AEStronglyMeasurable (fun x => (ν x i) * (F x i)) μ := by
          change
            MeasureTheory.AEStronglyMeasurable
              ((fun x => ν x i) * fun x => F x i) μ
          exact hmeasνi.mul hmeasFi
        have hbd : ∀ᵐ x ∂μ, |(ν x i) * (F x i)| ≤ (1 : ℝ) := by
          filter_upwards [hν_norm] with x hxν
          have hνi : |ν x i| ≤ (1 : ℝ) := by
            have hcoord : |ν x i| ≤ ‖ν x‖ := ForMathlib.abs_coord_le_norm (v := ν x) i
            exact le_trans hcoord hxν
          have hFi : |F x i| ≤ (1 : ℝ) := by
            have hcoord : |F x i| ≤ l2Norm (n := n) (F x) := abs_coord_le_l2Norm (n := n) (v := F x) i
            exact le_trans hcoord (F.l2Norm_le_one x)
          have : |(ν x i) * (F x i)| ≤ |ν x i| * |F x i| := by
            simp [abs_mul]
          have : |(ν x i) * (F x i)| ≤ (1 : ℝ) := by
            calc
              |(ν x i) * (F x i)| = |ν x i| * |F x i| := by simp [abs_mul]
              _ ≤ (1 : ℝ) * (1 : ℝ) := by
                    exact mul_le_mul hνi hFi (by positivity) (by positivity)
              _ = (1 : ℝ) := by simp
          exact this
        exact ForMathlib.MeasureTheory.integrable_of_ae_abs_le_const (μ := μ) (g := fun x => (ν x i) * (F x i))
          (C := (1 : ℝ)) (hg_meas := hmeas) (hg_bound := hbd)
      simpa using
        (MeasureTheory.integral_finsetSum (s := (Finset.univ : Finset (Fin n)))
          (f := fun i x => (ν x i) * (F x i)) (μ := μ) (by intro i hi; simpa using (hInt i))).symm

    simp [hsum, hint]

  refine ⟨μ, ν, hRep, hν_meas, hν_l2, ?_⟩
  · intro s hs
    -- Coordinatewise domination gives `μ s ≤ n · gaussianPerimeter A` (via `‖x‖₂ ≤ ‖x‖₁`).
    have hcoord_abs :
        ∀ i : Fin n, ∀ t : Set (Fin n → ℝ), MeasurableSet t →
          ENNReal.ofReal |sCoordSM i t| ≤ μCoord i t := by
      intro i t ht
      have habs_le_tv :
          ENNReal.ofReal |(sCoordSM i) t| ≤ (sCoordSM i).totalVariation t := by
        simpa using (ForMathlib.SignedMeasure.ofReal_abs_apply_le_totalVariation (s := sCoordSM i) ht)
      have htv_le :
          (sCoordSM i).totalVariation ≤ μCoord i := by
        let : MeasureTheory.IsFiniteMeasure (μCoord i) :=
          ⟨by simpa [lt_top_iff_ne_top] using hμCoordFinite i⟩
        simpa [sCoordSM, SignedMeasure.ofMeasureDensity] using
          (ForMathlib.SignedMeasure.totalVariation_ofMeasureDensity_le (μ := μCoord i)
            (g := gCoord i) (hg := hCoordIntegrable i) (habs := (by simpa using hCoordAbs i)))
      exact habs_le_tv.trans (by simpa using htv_le t)

    have hμ_univ_le_nsmul : μ Set.univ ≤ (n : ENNReal) * gaussianPerimeter (n := n) A := by
      have hμ_le_sum :
          μ Set.univ ≤ Finset.univ.sum (fun i : Fin n => μCoord i Set.univ) := by
        simpa [μ, D] using
          (Gaussian.VectorVariation.totalVariation_apply_le_sum_coord (n := n)
            (sCoordSM := sCoordSM) (μCoord := μCoord) hcoord_abs MeasurableSet.univ)
      have hsum_le :
          (Finset.univ.sum fun i : Fin n => μCoord i Set.univ) ≤
            (Finset.univ.sum fun _i : Fin n => gaussianPerimeter (n := n) A) := by
        refine Finset.sum_le_sum ?_
        intro i hi
        exact hCoordLe i Set.univ MeasurableSet.univ
      have hsum_const :
          (Finset.univ.sum fun _i : Fin n => gaussianPerimeter (n := n) A) =
            (n : ENNReal) * gaussianPerimeter (n := n) A := by
        classical
        simp [Finset.card_univ]
      exact hμ_le_sum.trans (hsum_le.trans_eq hsum_const)

    have _hμ_le_nsmul : μ s ≤ (n : ENNReal) * gaussianPerimeter (n := n) A :=
      ForMathlib.measure_le_of_univ_le (μ := μ) hμ_univ_le_nsmul s

    -- The sharp total-mass bound from duality and approximation by test fields
    -- (`mu_univ_le_gaussianPerimeter_of_representation_of_ae_unitNormal`).
    -- Monotonicity then gives the bound on `s`.
    have : μ.Regular := by infer_instance
    have hμ_univ_le :
        μ Set.univ ≤ gaussianPerimeter (n := n) A :=
      mu_univ_le_gaussianPerimeter_of_representation_of_ae_unitNormal (n := n)
        (A := A) hA (μ := μ) (ν := ν) hRep hν_meas hν_l2 hν_unit
    exact ForMathlib.measure_le_of_univ_le (μ := μ) hμ_univ_le s

end

end Gaussian
