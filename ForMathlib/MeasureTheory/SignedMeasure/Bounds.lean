import Mathlib.MeasureTheory.VectorMeasure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Integral.Bochner.Basic

import ForMathlib.MeasureTheory.SignedMeasure.WithDensity

/-!
# Signed-measure bounds via the total variation

For a signed measure `s`, the Radon–Nikodym derivative of `s` with respect to its total-variation
measure takes values in `[-1, 1]` almost everywhere (`ae_abs_rnDeriv_totalVariation_le_one`):
it is `1` a.e. for the positive Jordan part and `-1` a.e. for the negative one. This writes a
difference of two measures as `g · μ` with `|g| ≤ 1`. As a consequence,
`ENNReal.ofReal |s i| ≤ s.totalVariation i` for every measurable `i`
(`ofReal_abs_apply_le_totalVariation`).
-/

namespace ForMathlib

open _root_.MeasureTheory

noncomputable section

namespace SignedMeasure

variable {α : Type*} [MeasurableSpace α]

/-- The Radon–Nikodym derivative of a signed measure `s` with respect to its total variation is
bounded by `1` in absolute value, `s.totalVariation`-a.e. -/
theorem ae_abs_rnDeriv_totalVariation_le_one (s : MeasureTheory.SignedMeasure α) :
    (∀ᵐ x ∂s.totalVariation, |s.rnDeriv s.totalVariation x| ≤ (1 : ℝ)) := by
  classical
  set μ : Measure α := s.totalVariation
  set μPlus : Measure α := s.toJordanDecomposition.posPart
  set μMinus : Measure α := s.toJordanDecomposition.negPart
  have hμ : μ = μPlus + μMinus := by
    simp [μ, μPlus, μMinus, MeasureTheory.SignedMeasure.totalVariation]
  have hms : μPlus ⟂ₘ μMinus := by
    simpa [μPlus, μMinus] using s.toJordanDecomposition.mutuallySingular

  -- `μPlus`-a.e., `μPlus.rnDeriv μ = 1` and `μMinus.rnDeriv μ = 0`.
  have hPlus_rnDeriv :
      μPlus.rnDeriv μ =ᵐ[μPlus] 1 := by
    -- Reduce to `μPlus.rnDeriv (μPlus + μMinus) = μPlus.rnDeriv μPlus`.
    have hadd :
        μPlus.rnDeriv (μPlus + μMinus) =ᵐ[μPlus] μPlus.rnDeriv μPlus :=
      Measure.rnDeriv_add_right_of_mutuallySingular (μ := μPlus) (ν := μPlus) (ν' := μMinus) hms
    have hself : μPlus.rnDeriv μPlus =ᵐ[μPlus] 1 := μPlus.rnDeriv_self
    simpa [hμ] using hadd.trans hself

  have hMinus_rnDeriv_onPlus :
      μMinus.rnDeriv μ =ᵐ[μPlus] 0 := by
    have hadd :
        μMinus.rnDeriv (μPlus + μMinus) =ᵐ[μPlus] μMinus.rnDeriv μPlus :=
      Measure.rnDeriv_add_right_of_mutuallySingular (μ := μMinus) (ν := μPlus) (ν' := μMinus) hms
    have hzero :
        μMinus.rnDeriv μPlus =ᵐ[μPlus] 0 := by
      -- `μMinus ⟂ μPlus`.
      refine Measure.rnDeriv_eq_zero_of_mutuallySingular (μ := μMinus) (ν := μPlus) (ν' := μPlus)
        ?_ Measure.AbsolutelyContinuous.rfl
      exact hms.symm
    simpa [hμ] using hadd.trans hzero

  -- Symmetric statement on `μMinus`.
  have hMinus_rnDeriv :
      μMinus.rnDeriv μ =ᵐ[μMinus] 1 := by
    have hadd :
        μMinus.rnDeriv (μMinus + μPlus) =ᵐ[μMinus] μMinus.rnDeriv μMinus :=
      Measure.rnDeriv_add_right_of_mutuallySingular (μ := μMinus) (ν := μMinus) (ν' := μPlus) hms.symm
    have hself : μMinus.rnDeriv μMinus =ᵐ[μMinus] 1 := μMinus.rnDeriv_self
    simpa [hμ, add_comm, add_left_comm, add_assoc] using hadd.trans hself

  have hPlus_rnDeriv_onMinus :
      μPlus.rnDeriv μ =ᵐ[μMinus] 0 := by
    have hadd :
        μPlus.rnDeriv (μMinus + μPlus) =ᵐ[μMinus] μPlus.rnDeriv μMinus :=
      Measure.rnDeriv_add_right_of_mutuallySingular (μ := μPlus) (ν := μMinus) (ν' := μPlus) hms.symm
    have hzero :
        μPlus.rnDeriv μMinus =ᵐ[μMinus] 0 := by
      refine Measure.rnDeriv_eq_zero_of_mutuallySingular (μ := μPlus) (ν := μMinus) (ν' := μMinus)
        ?_ Measure.AbsolutelyContinuous.rfl
      exact hms
    simpa [hμ, add_comm, add_left_comm, add_assoc] using hadd.trans hzero

  -- Combine the `μPlus`-a.e. and `μMinus`-a.e. statements, using `μ = μPlus + μMinus` and
  -- `ae_add_measure_iff`.
  have h_ae_plus :
      (∀ᵐ x ∂μPlus, |s.rnDeriv μ x| ≤ (1 : ℝ)) := by
    -- On `μPlus`, `s.rnDeriv μ = (μPlus.rnDeriv μ).toReal - (μMinus.rnDeriv μ).toReal = 1`.
    have hEq :
        s.rnDeriv μ =ᵐ[μPlus] fun _ => (1 : ℝ) := by
      have hdef : s.rnDeriv μ = fun x =>
          (s.toJordanDecomposition.posPart.rnDeriv μ x).toReal -
            (s.toJordanDecomposition.negPart.rnDeriv μ x).toReal := by
        simp [MeasureTheory.SignedMeasure.rnDeriv_def, μ]
      have hdef' : s.rnDeriv μ = fun x => (μPlus.rnDeriv μ x).toReal - (μMinus.rnDeriv μ x).toReal := by
        simpa [μPlus, μMinus] using hdef
      filter_upwards [hPlus_rnDeriv, hMinus_rnDeriv_onPlus] with x hx1 hx2
      have hx1' : (μPlus.rnDeriv μ x).toReal = 1 := by
        simpa using congrArg ENNReal.toReal hx1
      have hx2' : (μMinus.rnDeriv μ x).toReal = 0 := by
        simpa using congrArg ENNReal.toReal hx2
      simp [hdef', hx1', hx2']
    filter_upwards [hEq] with x hx
    simp [hx]

  have h_ae_minus :
      (∀ᵐ x ∂μMinus, |s.rnDeriv μ x| ≤ (1 : ℝ)) := by
    have hEq :
        s.rnDeriv μ =ᵐ[μMinus] fun _ => (-1 : ℝ) := by
      have hdef : s.rnDeriv μ = fun x =>
          (s.toJordanDecomposition.posPart.rnDeriv μ x).toReal -
            (s.toJordanDecomposition.negPart.rnDeriv μ x).toReal := by
        simp [MeasureTheory.SignedMeasure.rnDeriv_def, μ]
      have hdef' : s.rnDeriv μ = fun x => (μPlus.rnDeriv μ x).toReal - (μMinus.rnDeriv μ x).toReal := by
        simpa [μPlus, μMinus] using hdef
      filter_upwards [hPlus_rnDeriv_onMinus, hMinus_rnDeriv] with x hx1 hx2
      have hx1' : (μPlus.rnDeriv μ x).toReal = 0 := by
        simpa using congrArg ENNReal.toReal hx1
      have hx2' : (μMinus.rnDeriv μ x).toReal = 1 := by
        simpa using congrArg ENNReal.toReal hx2
      simp [hdef', hx1', hx2']
    filter_upwards [hEq] with x hx
    simp [hx]

  have : (∀ᵐ x ∂μPlus + μMinus, |s.rnDeriv μ x| ≤ (1 : ℝ)) := by
    exact (MeasureTheory.ae_add_measure_iff (μ := μPlus) (ν := μMinus)).2 ⟨h_ae_plus, h_ae_minus⟩
  simpa [hμ, μ] using this

/-- `|s i| ≤ s.totalVariation i` for every measurable set `i`. -/
theorem ofReal_abs_apply_le_totalVariation (s : MeasureTheory.SignedMeasure α) {i : Set α}
    (hi : MeasurableSet i) :
    ENNReal.ofReal |s i| ≤ s.totalVariation i := by
  classical
  by_cases htop : s.totalVariation i = ⊤
  · simp [htop]
  -- Work w.r.t. the restricted measure, which is finite by `htop`.
  have hμFinite' : (s.totalVariation.restrict i) Set.univ ≠ ⊤ := by
    simp [Measure.restrict_apply, htop]
  let : MeasureTheory.IsFiniteMeasure (s.totalVariation.restrict i) :=
    ⟨by simp [lt_top_iff_ne_top]⟩

  have hs :
      s i =
        ∫ x in i, s.rnDeriv s.totalVariation x ∂s.totalVariation := by
    simpa using (ForMathlib.SignedMeasure.apply_eq_setIntegral_rnDeriv_totalVariation (s := s) hi)

  have habs :
      (∀ᵐ x ∂s.totalVariation.restrict i, |s.rnDeriv s.totalVariation x| ≤ (1 : ℝ)) := by
    -- Restrict the a.e. bound `|rnDeriv| ≤ 1` to `i`.
    simpa using
      (MeasureTheory.ae_restrict_of_ae (μ := s.totalVariation) (s := i)
        (ae_abs_rnDeriv_totalVariation_le_one (s := s)))

  have h1 :
      |∫ x in i, s.rnDeriv s.totalVariation x ∂s.totalVariation| ≤
        ∫ x in i, |s.rnDeriv s.totalVariation x| ∂s.totalVariation := by
    -- `abs_integral_le_integral_abs` on the restricted measure.
    simpa [Measure.restrict_restrict, Set.inter_univ] using
      (MeasureTheory.abs_integral_le_integral_abs (μ := s.totalVariation.restrict i)
        (f := fun x => s.rnDeriv s.totalVariation x))

  have h2 :
      ∫ x in i, |s.rnDeriv s.totalVariation x| ∂s.totalVariation ≤
        (s.totalVariation i).toReal := by
    -- Compare the integrand to the constant `1`.
    have hnonneg :
        (0 : α → ℝ) ≤ᵐ[s.totalVariation.restrict i] fun x => |s.rnDeriv s.totalVariation x| := by
      filter_upwards with x
      exact abs_nonneg _
    have hle :
        (fun x => |s.rnDeriv s.totalVariation x|) ≤ᵐ[s.totalVariation.restrict i] fun _ => (1 : ℝ) := by
      exact habs
    have hInt : Integrable (fun _ : α => (1 : ℝ)) (s.totalVariation.restrict i) := by
      simp only [enorm_one, ne_eq, ENNReal.one_ne_top, not_false_eq_true, integrable_const_enorm]
    have :
        (∫ x, |s.rnDeriv s.totalVariation x| ∂(s.totalVariation.restrict i)) ≤
          ∫ x, (1 : ℝ) ∂(s.totalVariation.restrict i) := by
      exact MeasureTheory.integral_mono_of_nonneg hnonneg hInt hle
    -- Rewrite the RHS as `(s.totalVariation i).toReal`.
    simpa [MeasureTheory.integral_const, Measure.restrict_apply, hi, MeasureTheory.Measure.real] using this

  have h :
      |s i| ≤ (s.totalVariation i).toReal := by
    -- `s i` is the integral of the Radon–Nikodym derivative over `i`; apply the two bounds.
    have : |s i| = |∫ x in i, s.rnDeriv s.totalVariation x ∂s.totalVariation| := by
      simp only [hs]
    exact this.trans_le (h1.trans h2)

  -- Convert to an `ENNReal` inequality.
  exact (ENNReal.ofReal_le_iff_le_toReal htop).2 h

end SignedMeasure

end
end ForMathlib
