import UniqueGames.LongCodeMOO.Analytic.Frontier
import UniqueGames.LongCodeMOO.Invariance.PrimitiveBasic

/-!
# The MOO analytic package from the invariance principle and the gluing bound

The soundness analysis of the `q`-ary long-code test uses the invariance principle of Mossel,
O'Donnell and Oleszkiewicz (MOO, "Noise stability of functions with low influences").  This file
names its two analytic inputs and derives from them the analytic package `MooAnalyticPackageQary`,
the power-law invariance statement `SmoothedInvarianceClipPowerLawQary` (for `q ≥ 2`) and the
local soundness statement `SingleFunctionLocalSoundnessQary` (for `q ≥ 2` and `0 < ρ < 1`).

* `MooUniformQaryThirdDerivInvarianceTheorem q ρ`: the bounded-degree `C^3` invariance principle,
  in which the Gaussian witness also matches the noise stability and the mean of the function.  It
  is stronger than the primitive-witness invariance theorem `MooUniformQaryA1PrimitiveTheorem q`,
  which asserts invariance for test functions only.
* `MooExplicitZetaGluingTheorem`: the `C^3` bound `|ζ'''| ≤ 40 / λ` for the piecewise-polynomial
  family `mooExplicitZeta`, proved as `mooExplicitZetaC3Bound` in
  `UniqueGames.LongCodeMOO.Zeta.Gluing`.
-/

namespace UniqueGames
section

noncomputable section

/-- The primitive-witness invariance theorem of the MOO argument (an alias of
`MooUniformQaryThirdDerivInvariancePrimitive`): for `0 < γ < 1`, `0 < τ < 1/2` and every
`[0, 1]`-valued `h` of mean `1/q` with small degree-`d` influences, a primitive witness exists. -/
abbrev MooUniformQaryA1PrimitiveTheorem
    (q : ℕ) [NeZero q] : Prop :=
  MooUniformQaryThirdDerivInvariancePrimitive q

/-- The bounded-degree `C^3` invariance principle at noise rate `ρ`, with a Gaussian witness that
also matches the noise stability and the mean (an alias of `MooUniformQaryDownstreamC3Target`). -/
abbrev MooUniformQaryThirdDerivInvarianceTheorem
    (q : ℕ) [NeZero q] (ρ : ℝ) : Prop :=
  MooUniformQaryDownstreamC3Target q ρ

/-- The `C^3` bound `|ζ'''| ≤ 40 / λ` for the explicit piecewise-polynomial family `mooExplicitZeta`
(an alias of `MooExplicitZetaC3Bound`). -/
abbrev MooExplicitZetaGluingTheorem : Prop :=
  MooExplicitZetaC3Bound

/-- The analytic package `MooAnalyticPackageQary q ρ` built from the `C^3` invariance principle and
the gluing bound. -/
noncomputable def mooAnalyticPackage_of_noteTargets
    {q : ℕ} [NeZero q] (ρ : ℝ)
    (hglue : MooExplicitZetaGluingTheorem)
    (hinv : MooUniformQaryThirdDerivInvarianceTheorem q ρ) :
    MooAnalyticPackageQary q ρ := by
  exact mooAnalyticPackage_of_explicitZetaC3Bound_and_c3Target (q := q) ρ hglue hinv

/-- For `q ≥ 2`, the `C^3` invariance principle and the gluing bound imply the power-law invariance
statement `SmoothedInvarianceClipPowerLawQary q ρ`. -/
theorem mooSmoothedClippingMainTheorem_of_noteTargets_of_two_le
    {q : ℕ} [NeZero q] (ρ : ℝ)
    (hq : 2 ≤ q)
    (hglue : MooExplicitZetaGluingTheorem)
    (hinv : MooUniformQaryThirdDerivInvarianceTheorem q ρ) :
    SmoothedInvarianceClipPowerLawQary q ρ := by
  exact smoothedInvarianceClipPowerLawQary_of_analyticPackage_of_two_le
    (q := q) ρ hq (mooAnalyticPackage_of_noteTargets (q := q) ρ hglue hinv)

/-- For `q ≥ 2` and `0 < ρ < 1`, the `C^3` invariance principle and the gluing bound imply the
single-function local soundness statement `SingleFunctionLocalSoundnessQary q ρ`. -/
theorem mooLocalSoundnessMainCorollary_of_noteTargets_of_two_le
    {q : ℕ} [NeZero q] (ρ : ℝ)
    (hq : 2 ≤ q)
    (hρ : 0 < ρ ∧ ρ < 1)
    (hglue : MooExplicitZetaGluingTheorem)
    (hinv : MooUniformQaryThirdDerivInvarianceTheorem q ρ) :
    SingleFunctionLocalSoundnessQary q ρ := by
  exact mooLocalSoundnessCorollary_of_explicitZetaC3Bound_and_c3Target_of_two_le
    (q := q) ρ hq hρ hglue hinv

end

end
end UniqueGames
