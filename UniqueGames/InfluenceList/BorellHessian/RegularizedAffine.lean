import UniqueGames.InfluenceList.Replacement.TwoVariableAffineDerivatives
import Gaussian.Borell.J.ProductDomination

/-!
# Derivative bounds for the regularized Borell function by affine change of variables

`borellJRegularized ρ δ` is Borell's function `J(·, ·; ρ)` composed in each coordinate with the
affine map `x ↦ δ + (1 - 2δ) x` (`borellJRegularized_eq_affineComparison`). This file applies the
general lemmas on `affineComparison` to transfer derivative bounds from `J` to `J_{ρ,δ}`: a
third-derivative bound `C` on a coordinate section becomes `|1 - 2δ|³ C`, an upper bound `-c` on a
second derivative becomes `-(1 - 2δ)² c`, and mixed-partial control `XMixedPartialControl` /
`YMixedPartialControl` rescales by `(1 - 2δ)²` and `affineThirdDerivativeScale`.
-/

namespace UniqueGames
section
open Gaussian

noncomputable section

/-- Borell's function `(x, y) ↦ J(x, y; ρ)` for fixed correlation `ρ`. -/
def borellJComparison (ρ : ℝ) : ℝ → ℝ → ℝ :=
  fun x y => borellJ x y ρ

theorem borellJRegularized_eq_affineComparison
    (ρ δ x y : ℝ) :
    borellJRegularized ρ δ x y =
      affineComparison (borellJComparison ρ) δ (1 - 2 * δ) x y := by
  rfl

/--
If the section `z ↦ J(z, δ + (1 - 2δ) y; ρ)` is `C³` with third derivative bounded by `C`, then
`x ↦ J_{ρ,δ}(x, y)` is `C³` with third derivative bounded by `|(1 - 2δ)³| C`.
-/
theorem borellJRegularized_xSection_thirdDerivBound
    {ρ δ y C : ℝ}
    (hsec :
      MooUniformThirdDerivBound
        (fun z : ℝ => borellJComparison ρ z (borellJRegularizedCoord δ y)) C) :
    MooUniformThirdDerivBound
      (fun x : ℝ => borellJRegularized ρ δ x y)
      (|(1 - 2 * δ) ^ (3 : ℕ)| * C) := by
  simpa [borellJRegularized, borellJRegularizedCoord, borellJComparison,
    affineComparison] using
    (affineComparison_xSection_thirdDerivBound
      (J := borellJComparison ρ) (a := δ) (s := 1 - 2 * δ) (y := y) hsec)

/--
If the section `z ↦ J(δ + (1 - 2δ) x, z; ρ)` is `C³` with third derivative bounded by `C`, then
`y ↦ J_{ρ,δ}(x, y)` is `C³` with third derivative bounded by `|(1 - 2δ)³| C`.
-/
theorem borellJRegularized_ySection_thirdDerivBound
    {ρ δ x C : ℝ}
    (hsec :
      MooUniformThirdDerivBound
        (fun z : ℝ => borellJComparison ρ (borellJRegularizedCoord δ x) z) C) :
    MooUniformThirdDerivBound
      (fun y : ℝ => borellJRegularized ρ δ x y)
      (|(1 - 2 * δ) ^ (3 : ℕ)| * C) := by
  simpa [borellJRegularized, borellJRegularizedCoord, borellJComparison,
    affineComparison] using
    (affineComparison_ySection_thirdDerivBound
      (J := borellJComparison ρ) (a := δ) (s := 1 - 2 * δ) (x := x) hsec)

/--
If the section `z ↦ J(z, δ + (1 - 2δ) y; ρ)` is `C²` and `∂²J/∂x² ≤ -c` at all regularized points
`(δ + (1 - 2δ) x, δ + (1 - 2δ) y)`, then `∂²J_{ρ,δ}/∂x² (x, y) ≤ -(1 - 2δ)² c` for all `x`.
-/
theorem borellJRegularized_xSecondSection_upper
    {ρ δ y c : ℝ}
    (hsec :
      ContDiff ℝ 2
        (fun z : ℝ => borellJComparison ρ z (borellJRegularizedCoord δ y)))
    (hupper :
      ∀ x : ℝ,
        xSecondSection (borellJComparison ρ)
          (borellJRegularizedCoord δ x) (borellJRegularizedCoord δ y) ≤ -c) :
    ∀ x : ℝ,
      iteratedDeriv 2 (fun z : ℝ => borellJRegularized ρ δ z y) x
        ≤ -((1 - 2 * δ) ^ (2 : ℕ) * c) := by
  have h :=
    affineComparison_xSecondSection_upper
      (J := borellJComparison ρ) (a := δ) (s := 1 - 2 * δ) (y := y)
      (by simpa [borellJRegularizedCoord] using hsec)
      (by simpa [borellJRegularizedCoord] using hupper)
  simpa [borellJRegularized, borellJRegularizedCoord, borellJComparison,
    affineComparison] using h

/--
If the section `z ↦ J(δ + (1 - 2δ) x, z; ρ)` is `C²` and `∂²J/∂y² ≤ -c` at all regularized points,
then `∂²J_{ρ,δ}/∂y² (x, y) ≤ -(1 - 2δ)² c` for all `y`.
-/
theorem borellJRegularized_ySecondSection_upper
    {ρ δ x c : ℝ}
    (hsec :
      ContDiff ℝ 2
        (fun z : ℝ => borellJComparison ρ (borellJRegularizedCoord δ x) z))
    (hupper :
      ∀ y : ℝ,
        ySecondSection (borellJComparison ρ)
          (borellJRegularizedCoord δ x) (borellJRegularizedCoord δ y) ≤ -c) :
    ∀ y : ℝ,
      iteratedDeriv 2 (fun z : ℝ => borellJRegularized ρ δ x z) y
        ≤ -((1 - 2 * δ) ^ (2 : ℕ) * c) := by
  have h :=
    affineComparison_ySecondSection_upper
      (J := borellJComparison ρ) (a := δ) (s := 1 - 2 * δ) (x := x)
      (by simpa [borellJRegularizedCoord] using hsec)
      (by simpa [borellJRegularizedCoord] using hupper)
  simpa [borellJRegularized, borellJRegularizedCoord, borellJComparison,
    affineComparison] using h

/--
`XMixedPartialControl` for `J` at the regularized point, with mixed partial `Jxy` and constant
`C`, gives `XMixedPartialControl` for `J_{ρ,δ}` at `(x, y)` with mixed partial `(1 - 2δ)² Jxy`
and constant `affineThirdDerivativeScale (1 - 2δ) C`.
-/
theorem borellJRegularized_xMixedPartialControl
    {ρ δ x y Jxy C : ℝ}
    (hcontrol :
      XMixedPartialControl (borellJComparison ρ)
        (borellJRegularizedCoord δ x) (borellJRegularizedCoord δ y) Jxy C) :
    XMixedPartialControl
      (fun x y : ℝ => borellJRegularized ρ δ x y) x y
      ((1 - 2 * δ) ^ (2 : ℕ) * Jxy)
      (affineThirdDerivativeScale (1 - 2 * δ) C) := by
  change
    XMixedPartialControl
      (affineComparison (borellJComparison ρ) δ (1 - 2 * δ)) x y
      ((1 - 2 * δ) ^ (2 : ℕ) * Jxy)
      (affineThirdDerivativeScale (1 - 2 * δ) C)
  exact affineComparison_xMixedPartialControl
    (J := borellJComparison ρ) (a := δ) (s := 1 - 2 * δ)
    (x := x) (y := y) (Jxy := Jxy) (C := C) hcontrol

/--
`YMixedPartialControl` for `J` at the regularized point, with mixed partial `Jxy` and constant
`C`, gives `YMixedPartialControl` for `J_{ρ,δ}` at `(x, y)` with mixed partial `(1 - 2δ)² Jxy`
and constant `affineThirdDerivativeScale (1 - 2δ) C`.
-/
theorem borellJRegularized_yMixedPartialControl
    {ρ δ x y Jxy C : ℝ}
    (hcontrol :
      YMixedPartialControl (borellJComparison ρ)
        (borellJRegularizedCoord δ x) (borellJRegularizedCoord δ y) Jxy C) :
    YMixedPartialControl
      (fun x y : ℝ => borellJRegularized ρ δ x y) x y
      ((1 - 2 * δ) ^ (2 : ℕ) * Jxy)
      (affineThirdDerivativeScale (1 - 2 * δ) C) := by
  change
    YMixedPartialControl
      (affineComparison (borellJComparison ρ) δ (1 - 2 * δ)) x y
      ((1 - 2 * δ) ^ (2 : ℕ) * Jxy)
      (affineThirdDerivativeScale (1 - 2 * δ) C)
  exact affineComparison_yMixedPartialControl
    (J := borellJComparison ρ) (a := δ) (s := 1 - 2 * δ)
    (x := x) (y := y) (Jxy := Jxy) (C := C) hcontrol

end

end
end UniqueGames
