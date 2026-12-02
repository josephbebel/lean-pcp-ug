import UniqueGames.LongCodeMOO.Zeta.Explicit
import UniqueGames.LongCodeMOO.Analytic.Package

/-!
# The analytic package from the explicit `ζ` family

This file builds the analytic package `MooAnalyticPackageQary` from two inputs:

* the bounded-degree `C^3` invariance hypothesis `MooUniformQaryC3InvarianceTarget`
  (`MooBoundedDegreeC3InvarianceQary` at the class `MooUniformThirdDerivBound`);
* the approximation and derivative bounds for the explicit piecewise-polynomial family
  `mooExplicitZeta`, either as `MooExplicitZetaSmoothApproximation` or as the third-derivative
  bound `MooExplicitZetaC3Bound`.

It then states the resulting power-law invariance and local-soundness theorems.

The `C^3` hypothesis is stronger than the invariance statement for primitive witnesses,
`MooUniformQaryA1PrimitiveTheorem`: it also asks that the same Gaussian witness match the noise
stability of `h`, which a comparison of test-function expectations does not give.
-/

namespace UniqueGames
section

noncomputable section

/-- The bounded-degree `C^3` invariance hypothesis at the class `MooUniformThirdDerivBound`.
Beyond invariance for test functions, it asks that the witness match the noise stability and
the mean. -/
abbrev MooUniformQaryDownstreamC3Target
    (q : ℕ) [NeZero q] (ρ : ℝ) : Prop :=
  MooBoundedDegreeC3InvarianceQary MooUniformThirdDerivBound q ρ

/-- An alternative name for `MooUniformQaryDownstreamC3Target`. -/
abbrev MooUniformQaryC3InvarianceTarget
    (q : ℕ) [NeZero q] (ρ : ℝ) : Prop :=
  MooUniformQaryDownstreamC3Target q ρ

/-- The analytic package with the rescaled explicit family `mooExplicitZetaWitness`, from the
bounds `MooExplicitZetaSmoothApproximation` on `mooExplicitZeta` and the `C^3` invariance
hypothesis. -/
noncomputable def mooAnalyticPackage_of_explicitZeta_and_c3Target
    {q : ℕ} [NeZero q] (ρ : ℝ)
    (hζ : MooExplicitZetaSmoothApproximation)
    (hc3 : MooUniformQaryDownstreamC3Target q ρ) :
    MooAnalyticPackageQary q ρ := by
  refine ⟨mooExplicitZetaWitness, ?_, hc3⟩
  exact mooZetaSmoothApproximationC3Family_of_explicitZeta hζ

/-- For `q ≥ 2`, the power-law invariance statement from the explicit `ζ` family's bounds and the
`C^3` invariance hypothesis. -/
theorem mooSmoothedInvarianceWithClippingQary_of_explicitZeta_and_c3Target_of_two_le
    {q : ℕ} [NeZero q] (ρ : ℝ)
    (hq : 2 ≤ q)
    (hζ : MooExplicitZetaSmoothApproximation)
    (hc3 : MooUniformQaryDownstreamC3Target q ρ) :
    SmoothedInvarianceClipPowerLawQary q ρ := by
  exact smoothedInvarianceClipPowerLawQary_of_analyticPackage_of_two_le
    (q := q) ρ hq (mooAnalyticPackage_of_explicitZeta_and_c3Target (q := q) ρ hζ hc3)

/-- Single-function local soundness from the explicit `ζ` family's bounds and the `C^3`
invariance hypothesis. -/
theorem mooLocalSoundnessCorollary_of_explicitZeta_and_c3Target_of_two_le
    {q : ℕ} [NeZero q] (ρ : ℝ)
    (hq : 2 ≤ q)
    (hρ : 0 < ρ ∧ ρ < 1)
    (hζ : MooExplicitZetaSmoothApproximation)
    (hc3 : MooUniformQaryDownstreamC3Target q ρ) :
    SingleFunctionLocalSoundnessQary q ρ := by
  exact singleFunctionLocalSoundness_qary_of_analyticPackage_of_two_le
    (q := q) ρ hq hρ
    (mooAnalyticPackage_of_explicitZeta_and_c3Target (q := q) ρ hζ hc3)

end

end
end UniqueGames

namespace UniqueGames
section

/-- The analytic package from the third-derivative bound `MooExplicitZetaC3Bound` for the
explicit family and the `C^3` invariance hypothesis. -/
noncomputable def mooAnalyticPackage_of_explicitZetaC3Bound_and_c3Target
    {q : ℕ} [NeZero q] (ρ : ℝ)
    (hζc3 : MooExplicitZetaC3Bound)
    (hc3 : MooUniformQaryDownstreamC3Target q ρ) :
    MooAnalyticPackageQary q ρ := by
  exact mooAnalyticPackage_of_explicitZeta_and_c3Target (q := q) ρ
    (mooExplicitZetaSmoothApproximation_of_c3Bound hζc3) hc3

/-- Single-function local soundness from `MooExplicitZetaC3Bound` and the `C^3` invariance
hypothesis. -/
theorem mooLocalSoundnessCorollary_of_explicitZetaC3Bound_and_c3Target_of_two_le
    {q : ℕ} [NeZero q] (ρ : ℝ)
    (hq : 2 ≤ q)
    (hρ : 0 < ρ ∧ ρ < 1)
    (hζc3 : MooExplicitZetaC3Bound)
    (hc3 : MooUniformQaryDownstreamC3Target q ρ) :
    SingleFunctionLocalSoundnessQary q ρ := by
  exact singleFunctionLocalSoundness_qary_of_analyticPackage_of_two_le
    (q := q) ρ hq hρ
    (mooAnalyticPackage_of_explicitZetaC3Bound_and_c3Target (q := q) ρ hζc3 hc3)

end
end UniqueGames
