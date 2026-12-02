import UniqueGames.InfluenceList.Replacement.PairAnalytic
import UniqueGames.InfluenceList.Replacement.Scalar.FirstTaylor

/-!
# Mixed Taylor control for one-coordinate replacement

In the one-coordinate replacement step (an invariance-principle argument in the style of
Mossel–O'Donnell–Oleszkiewicz), the two-variable part of the Taylor expansion of `J` is the mixed
second difference `K(a, b) = J(x+a, y+b) - J(x+a, y) - J(x, y+b) + J(x, y)`. This file reduces
the bound `K(a,b) ≤ Jxy ab + C (|a|² |b| + |a| |b|²)` to one-variable estimates: a first-order
Taylor bound for the increment in one coordinate, and a quadratic bound on how the derivative of
that increment varies in the other coordinate. Both orders (`x` first, `y` first) are provided.

The final two theorems insert the resulting mixed bound into
`Probability.FiniteProbabilityMass.pairOneCoordinateReplacement_le_of_maxCorr_scalarTaylorStrongConcavity_fourthMoment`.
-/

namespace UniqueGames
section

noncomputable section

/--
Derivative, in the first coordinate, of the second-coordinate increment
`u ↦ J u (y + b) - J u y` at `x`.
-/
def xMixedDerivativeIncrement (J : ℝ → ℝ → ℝ) (x y b : ℝ) : ℝ :=
  deriv (fun u : ℝ => J u (y + b) - J u y) x

/--
Derivative, in the second coordinate, of the first-coordinate increment
`v ↦ J (x + a) v - J x v` at `y`.
-/
def yMixedDerivativeIncrement (J : ℝ → ℝ → ℝ) (x y a : ℝ) : ℝ :=
  deriv (fun v : ℝ => J (x + a) v - J x v) y

/--
One-sided mixed Taylor control using the `x` direction first.

The first field is the Taylor estimate in `x` for the `y`-increment.  The
second field says that the corresponding `x` derivative is approximated by
`Jxy * b` with quadratic error in the `y` displacement.
-/
structure XMixedTaylorControl
    (J : ℝ → ℝ → ℝ) (x y Jxy C : ℝ) : Prop where
  increment_le :
    ∀ a b : ℝ,
      mixedSecondDifference J x y a b
        ≤ xMixedDerivativeIncrement J x y b * a + C * |b| * |a| ^ (2 : ℕ)
  derivative_error_le :
    ∀ b : ℝ,
      |xMixedDerivativeIncrement J x y b - Jxy * b| ≤ C * |b| ^ (2 : ℕ)

/--
One-sided mixed Taylor control using the `y` direction first.

This is the symmetric version of `XMixedTaylorControl`.
-/
structure YMixedTaylorControl
    (J : ℝ → ℝ → ℝ) (x y Jxy C : ℝ) : Prop where
  increment_le :
    ∀ a b : ℝ,
      mixedSecondDifference J x y a b
        ≤ yMixedDerivativeIncrement J x y a * b + C * |a| * |b| ^ (2 : ℕ)
  derivative_error_le :
    ∀ a : ℝ,
      |yMixedDerivativeIncrement J x y a - Jxy * a| ≤ C * |a| ^ (2 : ℕ)

/--
`x`-first analytic input: for every `b`, the section `u ↦ J u (y + b) - J u y` is `C²` with
second derivative bounded by `C |b|`, and its derivative at `x` is `Jxy b` up to an error
`C |b|²`.
-/
structure XMixedSecondDerivControl
    (J : ℝ → ℝ → ℝ) (x y Jxy C : ℝ) : Prop where
  second_deriv_bound :
    ∀ b : ℝ,
      MooUniformSecondDerivBound (fun u : ℝ => J u (y + b) - J u y) (C * |b|)
  derivative_error_le :
    ∀ b : ℝ,
      |xMixedDerivativeIncrement J x y b - Jxy * b| ≤ C * |b| ^ (2 : ℕ)

/--
`y`-first analytic input, symmetric to `XMixedSecondDerivControl`: for every `a`, the section
`v ↦ J (x + a) v - J x v` is `C²` with second derivative bounded by `C |a|`, and its derivative
at `y` is `Jxy a` up to an error `C |a|²`.
-/
structure YMixedSecondDerivControl
    (J : ℝ → ℝ → ℝ) (x y Jxy C : ℝ) : Prop where
  second_deriv_bound :
    ∀ a : ℝ,
      MooUniformSecondDerivBound (fun v : ℝ => J (x + a) v - J x v) (C * |a|)
  derivative_error_le :
    ∀ a : ℝ,
      |yMixedDerivativeIncrement J x y a - Jxy * a| ≤ C * |a| ^ (2 : ℕ)

/--
`x`-first derivative variation input: the function `b ↦ ∂ₓ[J(x, y+b) - J(x, y)]` is `C²` with
second derivative bounded by `C`, vanishes at `b = 0`, and has derivative `Jxy` there. This is
the one-variable form of a bound on the third partial `J_xyy`.
-/
structure XMixedDerivativeVariationControl
    (J : ℝ → ℝ → ℝ) (x y Jxy C : ℝ) : Prop where
  second_deriv_bound :
    MooUniformSecondDerivBound (fun b : ℝ => xMixedDerivativeIncrement J x y b) C
  zero_increment :
    xMixedDerivativeIncrement J x y 0 = 0
  deriv_at_zero :
    deriv (fun b : ℝ => xMixedDerivativeIncrement J x y b) 0 = Jxy

/--
`y`-first derivative variation input, symmetric to `XMixedDerivativeVariationControl`: the
function `a ↦ ∂ᵧ[J(x+a, y) - J(x, y)]` is `C²` with second derivative bounded by `C`, vanishes
at `a = 0`, and has derivative `Jxy` there. This corresponds to a bound on `J_xxy`.
-/
structure YMixedDerivativeVariationControl
    (J : ℝ → ℝ → ℝ) (x y Jxy C : ℝ) : Prop where
  second_deriv_bound :
    MooUniformSecondDerivBound (fun a : ℝ => yMixedDerivativeIncrement J x y a) C
  zero_increment :
    yMixedDerivativeIncrement J x y 0 = 0
  deriv_at_zero :
    deriv (fun a : ℝ => yMixedDerivativeIncrement J x y a) 0 = Jxy

/--
`x`-first mixed analytic input in terms of third partials: the bound `C |b|` on the second
`x`-derivative of the `y`-increment (a bound on `J_xxy`) controls the Taylor remainder in `x`,
and `XMixedDerivativeVariationControl` (a bound on `J_xyy`) controls the variation of the base
derivative in `y`.
-/
structure XMixedAnalyticControl
    (J : ℝ → ℝ → ℝ) (x y Jxy C : ℝ) : Prop where
  section_second_deriv_bound :
    ∀ b : ℝ,
      MooUniformSecondDerivBound (fun u : ℝ => J u (y + b) - J u y) (C * |b|)
  derivative_variation :
    XMixedDerivativeVariationControl J x y Jxy C

/--
`y`-first mixed analytic input in terms of third partials, symmetric to `XMixedAnalyticControl`.
-/
structure YMixedAnalyticControl
    (J : ℝ → ℝ → ℝ) (x y Jxy C : ℝ) : Prop where
  section_second_deriv_bound :
    ∀ a : ℝ,
      MooUniformSecondDerivBound (fun v : ℝ => J (x + a) v - J x v) (C * |a|)
  derivative_variation :
    YMixedDerivativeVariationControl J x y Jxy C

theorem mul_le_abs_mul_abs (r s : ℝ) :
    r * s ≤ |r| * |s| := by
  calc
    r * s ≤ |r * s| := le_abs_self (r * s)
    _ = |r| * |s| := by rw [abs_mul]

/--
Bounded second derivative of the `y`-increment section gives the first field of
`XMixedTaylorControl`.
-/
theorem xMixedTaylorControl_of_secondDerivControl
    (J : ℝ → ℝ → ℝ) {x y Jxy C : ℝ}
    (hcontrol : XMixedSecondDerivControl J x y Jxy C) :
    XMixedTaylorControl J x y Jxy C where
  increment_le := by
    intro a b
    have htaylor :=
      firstOrderTaylorPointwise_le_of_secondDerivBound
        (φ := fun u : ℝ => J u (y + b) - J u y)
        (x := x) (a := a) (M := C * |b|)
        (hcontrol.second_deriv_bound b)
    calc
      mixedSecondDifference J x y a b
          =
        (J (x + a) (y + b) - J (x + a) y) -
          (J x (y + b) - J x y) := by
          unfold mixedSecondDifference
          ring
      _ ≤ xMixedDerivativeIncrement J x y b * a +
          C * |b| * |a| ^ (2 : ℕ) := by
          simpa [xMixedDerivativeIncrement, mul_assoc] using htaylor
  derivative_error_le := hcontrol.derivative_error_le

/--
Bounded second derivative of the `x`-increment section gives the symmetric
`y`-first mixed Taylor control.
-/
theorem yMixedTaylorControl_of_secondDerivControl
    (J : ℝ → ℝ → ℝ) {x y Jxy C : ℝ}
    (hcontrol : YMixedSecondDerivControl J x y Jxy C) :
    YMixedTaylorControl J x y Jxy C where
  increment_le := by
    intro a b
    have htaylor :=
      firstOrderTaylorPointwise_le_of_secondDerivBound
        (φ := fun v : ℝ => J (x + a) v - J x v)
        (x := y) (a := b) (M := C * |a|)
        (hcontrol.second_deriv_bound a)
    calc
      mixedSecondDifference J x y a b
          =
        (J (x + a) (y + b) - J x (y + b)) -
          (J (x + a) y - J x y) := by
          unfold mixedSecondDifference
          ring
      _ ≤ yMixedDerivativeIncrement J x y a * b +
          C * |a| * |b| ^ (2 : ℕ) := by
          simpa [yMixedDerivativeIncrement, mul_assoc] using htaylor
  derivative_error_le := hcontrol.derivative_error_le

theorem xMixedDerivative_error_le_of_variationControl
    (J : ℝ → ℝ → ℝ) {x y Jxy C b : ℝ}
    (hvariation : XMixedDerivativeVariationControl J x y Jxy C) :
    |xMixedDerivativeIncrement J x y b - Jxy * b| ≤ C * |b| ^ (2 : ℕ) :=
  abs_sub_linear_at_zero_le_of_secondDerivBound
    (φ := fun b : ℝ => xMixedDerivativeIncrement J x y b)
    (slope := Jxy) (t := b) (M := C)
    hvariation.second_deriv_bound
    hvariation.zero_increment
    hvariation.deriv_at_zero

theorem yMixedDerivative_error_le_of_variationControl
    (J : ℝ → ℝ → ℝ) {x y Jxy C a : ℝ}
    (hvariation : YMixedDerivativeVariationControl J x y Jxy C) :
    |yMixedDerivativeIncrement J x y a - Jxy * a| ≤ C * |a| ^ (2 : ℕ) :=
  abs_sub_linear_at_zero_le_of_secondDerivBound
    (φ := fun a : ℝ => yMixedDerivativeIncrement J x y a)
    (slope := Jxy) (t := a) (M := C)
    hvariation.second_deriv_bound
    hvariation.zero_increment
    hvariation.deriv_at_zero

theorem xMixedSecondDerivControl_of_analyticControl
    (J : ℝ → ℝ → ℝ) {x y Jxy C : ℝ}
    (hcontrol : XMixedAnalyticControl J x y Jxy C) :
    XMixedSecondDerivControl J x y Jxy C where
  second_deriv_bound := hcontrol.section_second_deriv_bound
  derivative_error_le := by
    intro b
    exact xMixedDerivative_error_le_of_variationControl
      (J := J) (x := x) (y := y) (Jxy := Jxy) (C := C) (b := b)
      hcontrol.derivative_variation

theorem yMixedSecondDerivControl_of_analyticControl
    (J : ℝ → ℝ → ℝ) {x y Jxy C : ℝ}
    (hcontrol : YMixedAnalyticControl J x y Jxy C) :
    YMixedSecondDerivControl J x y Jxy C where
  second_deriv_bound := hcontrol.section_second_deriv_bound
  derivative_error_le := by
    intro a
    exact yMixedDerivative_error_le_of_variationControl
      (J := J) (x := x) (y := y) (Jxy := Jxy) (C := C) (a := a)
      hcontrol.derivative_variation

/--
`x`-first Taylor control implies the mixed second-difference bound
`K(a,b) ≤ Jxy ab + C (|a|² |b| + |a| |b|²)`, the one-sided form of
`K(a,b) = Jxy ab + O(|a|² |b| + |a| |b|²)`.
-/
theorem mixedSecondDifference_le_of_xMixedTaylorControl
    (J : ℝ → ℝ → ℝ) {x y Jxy C a b : ℝ}
    (hcontrol : XMixedTaylorControl J x y Jxy C) :
    mixedSecondDifference J x y a b
      ≤ Jxy * (a * b) +
        C * (|a| ^ (2 : ℕ) * |b| + |a| * |b| ^ (2 : ℕ)) := by
  let D : ℝ := xMixedDerivativeIncrement J x y b
  have hinc :
      mixedSecondDifference J x y a b
        ≤ D * a + C * |b| * |a| ^ (2 : ℕ) := by
    simpa [D] using hcontrol.increment_le a b
  have hder :
      |D - Jxy * b| ≤ C * |b| ^ (2 : ℕ) := by
    simpa [D] using hcontrol.derivative_error_le b
  have herr :
      (D - Jxy * b) * a ≤ C * |b| ^ (2 : ℕ) * |a| := by
    calc
      (D - Jxy * b) * a ≤ |D - Jxy * b| * |a| :=
        mul_le_abs_mul_abs (D - Jxy * b) a
      _ ≤ C * |b| ^ (2 : ℕ) * |a| :=
        mul_le_mul_of_nonneg_right hder (abs_nonneg a)
  have hlinear :
      D * a ≤ Jxy * (a * b) + C * |a| * |b| ^ (2 : ℕ) := by
    have hdecomp :
        D * a = Jxy * (a * b) + (D - Jxy * b) * a := by
      ring
    calc
      D * a = Jxy * (a * b) + (D - Jxy * b) * a := hdecomp
      _ ≤ Jxy * (a * b) + C * |b| ^ (2 : ℕ) * |a| := by
        linarith
      _ = Jxy * (a * b) + C * |a| * |b| ^ (2 : ℕ) := by
        ring
  calc
    mixedSecondDifference J x y a b
        ≤ D * a + C * |b| * |a| ^ (2 : ℕ) := hinc
    _ ≤ (Jxy * (a * b) + C * |a| * |b| ^ (2 : ℕ)) +
          C * |b| * |a| ^ (2 : ℕ) := by
        linarith
    _ = Jxy * (a * b) +
          C * (|a| ^ (2 : ℕ) * |b| + |a| * |b| ^ (2 : ℕ)) := by
        ring

/--
The same mixed estimate follows from the symmetric `y`-first Taylor control.
-/
theorem mixedSecondDifference_le_of_yMixedTaylorControl
    (J : ℝ → ℝ → ℝ) {x y Jxy C a b : ℝ}
    (hcontrol : YMixedTaylorControl J x y Jxy C) :
    mixedSecondDifference J x y a b
      ≤ Jxy * (a * b) +
        C * (|a| ^ (2 : ℕ) * |b| + |a| * |b| ^ (2 : ℕ)) := by
  let D : ℝ := yMixedDerivativeIncrement J x y a
  have hinc :
      mixedSecondDifference J x y a b
        ≤ D * b + C * |a| * |b| ^ (2 : ℕ) := by
    simpa [D] using hcontrol.increment_le a b
  have hder :
      |D - Jxy * a| ≤ C * |a| ^ (2 : ℕ) := by
    simpa [D] using hcontrol.derivative_error_le a
  have herr :
      (D - Jxy * a) * b ≤ C * |a| ^ (2 : ℕ) * |b| := by
    calc
      (D - Jxy * a) * b ≤ |D - Jxy * a| * |b| :=
        mul_le_abs_mul_abs (D - Jxy * a) b
      _ ≤ C * |a| ^ (2 : ℕ) * |b| :=
        mul_le_mul_of_nonneg_right hder (abs_nonneg b)
  have hlinear :
      D * b ≤ Jxy * (a * b) + C * |a| ^ (2 : ℕ) * |b| := by
    have hdecomp :
        D * b = Jxy * (a * b) + (D - Jxy * a) * b := by
      ring
    calc
      D * b = Jxy * (a * b) + (D - Jxy * a) * b := hdecomp
      _ ≤ Jxy * (a * b) + C * |a| ^ (2 : ℕ) * |b| := by
        linarith
  calc
    mixedSecondDifference J x y a b
        ≤ D * b + C * |a| * |b| ^ (2 : ℕ) := hinc
    _ ≤ (Jxy * (a * b) + C * |a| ^ (2 : ℕ) * |b|) +
          C * |a| * |b| ^ (2 : ℕ) := by
        linarith
    _ = Jxy * (a * b) +
          C * (|a| ^ (2 : ℕ) * |b| + |a| * |b| ^ (2 : ℕ)) := by
        ring

section
open Probability

variable {X Y : Type*} [Fintype X] [Fintype Y]

/--
One-coordinate replacement for a correlated pair, with the mixed bound supplied by `x`-first
mixed Taylor control. For a joint distribution `P` on `X × Y` of maximal correlation at most
`ρ`, mean-zero `A`, `B` with second moments `α`, `β` and fourth moments at most `(Kα)²`, `(Kβ)²`,
and `J` with third-derivative bound `C₃`, `c₀`-strong concavity in each coordinate on intervals
containing all moves, and the Borell-type matrix inequality `hmatrix`,
`E_P[J(x + A, y + B)] ≤ J(x, y) +
oneCoordinateReplacementConstant C₃ K c₀ (JxyBound * ρ) · commonInfluenceError α β`.
-/
theorem _root_.Probability.FiniteProbabilityMass.pairOneCoordinateReplacement_le_of_maxCorr_scalarTaylorStrongConcavity_xMixedTaylor_fourthMoment
    (P : FiniteProbabilityMass (X × Y))
    (J : ℝ → ℝ → ℝ) (x y : ℝ) (A : X → ℝ) (B : Y → ℝ)
    {lx rx ly ry Jxy JxyBound ρ α β cov C₃ K c₀ : ℝ}
    (hmax : P.PairMaximalCorrelationAtMost ρ)
    (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hK : 0 ≤ K)
    (hc₀ : 0 < c₀) (hJxyBound : 0 < JxyBound) (hρ : 0 < ρ)
    (hAmean : P.leftAvg A = 0)
    (hBmean : P.rightAvg B = 0)
    (hA2 : P.leftSecondMoment A = α)
    (hB2 : P.rightSecondMoment B = β)
    (hcov : P.pairProductAvg A B = cov)
    (hJxy : 0 ≤ Jxy)
    (hJxy_le : Jxy ≤ JxyBound)
    (hmatrix :
      ∀ s t : ℝ,
        oneCoordJxx J x y * s ^ (2 : ℕ) + 2 * ρ * Jxy * (s * t) +
          oneCoordJyy J x y * t ^ (2 : ℕ) ≤ 0)
    (hA4 : P.leftFourthAbsMoment A ≤ (K * α) ^ (2 : ℕ))
    (hB4 : P.rightFourthAbsMoment B ≤ (K * β) ^ (2 : ℕ))
    (hJxTaylor : MooUniformThirdDerivBound (fun z : ℝ => J z y) C₃)
    (hJyTaylor : MooUniformThirdDerivBound (fun z : ℝ => J x z) C₃)
    (hstrongX :
      StrongConcaveOn (Set.Icc lx rx) c₀ (fun z : ℝ => J z y))
    (hstrongY :
      StrongConcaveOn (Set.Icc ly ry) c₀ (fun z : ℝ => J x z))
    (hx_mem : x ∈ Set.Icc lx rx)
    (hy_mem : y ∈ Set.Icc ly ry)
    (hA_range : ∀ u : X, x + A u ∈ Set.Icc lx rx)
    (hB_range : ∀ v : Y, y + B v ∈ Set.Icc ly ry)
    (hmixedTaylor : XMixedTaylorControl J x y Jxy C₃) :
    P.avg (fun xy : X × Y => J (x + A xy.1) (y + B xy.2))
      ≤ J x y +
        oneCoordinateReplacementConstant C₃ K c₀ (JxyBound * ρ) *
          commonInfluenceError α β := by
  exact
    P.pairOneCoordinateReplacement_le_of_maxCorr_scalarTaylorStrongConcavity_fourthMoment
      (J := J) (x := x) (y := y) (A := A) (B := B)
      (lx := lx) (rx := rx) (ly := ly) (ry := ry)
      (Jxy := Jxy) (JxyBound := JxyBound) (ρ := ρ)
      (α := α) (β := β) (cov := cov) (C₃ := C₃) (K := K) (c₀ := c₀)
      hmax hα hβ hK hc₀ hJxyBound hρ
      hAmean hBmean hA2 hB2 hcov hJxy hJxy_le hmatrix hA4 hB4
      hJxTaylor hJyTaylor hstrongX hstrongY hx_mem hy_mem hA_range hB_range
      (fun xy =>
        mixedSecondDifference_le_of_xMixedTaylorControl
          (J := J) (x := x) (y := y) (Jxy := Jxy) (C := C₃)
          (a := A xy.1) (b := B xy.2) hmixedTaylor)

/--
One-coordinate replacement for a correlated pair, with the mixed bound supplied by `y`-first
mixed Taylor control; otherwise identical to the `x`-first version
`pairOneCoordinateReplacement_le_of_maxCorr_scalarTaylorStrongConcavity_xMixedTaylor_fourthMoment`.
-/
theorem _root_.Probability.FiniteProbabilityMass.pairOneCoordinateReplacement_le_of_maxCorr_scalarTaylorStrongConcavity_yMixedTaylor_fourthMoment
    (P : FiniteProbabilityMass (X × Y))
    (J : ℝ → ℝ → ℝ) (x y : ℝ) (A : X → ℝ) (B : Y → ℝ)
    {lx rx ly ry Jxy JxyBound ρ α β cov C₃ K c₀ : ℝ}
    (hmax : P.PairMaximalCorrelationAtMost ρ)
    (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hK : 0 ≤ K)
    (hc₀ : 0 < c₀) (hJxyBound : 0 < JxyBound) (hρ : 0 < ρ)
    (hAmean : P.leftAvg A = 0)
    (hBmean : P.rightAvg B = 0)
    (hA2 : P.leftSecondMoment A = α)
    (hB2 : P.rightSecondMoment B = β)
    (hcov : P.pairProductAvg A B = cov)
    (hJxy : 0 ≤ Jxy)
    (hJxy_le : Jxy ≤ JxyBound)
    (hmatrix :
      ∀ s t : ℝ,
        oneCoordJxx J x y * s ^ (2 : ℕ) + 2 * ρ * Jxy * (s * t) +
          oneCoordJyy J x y * t ^ (2 : ℕ) ≤ 0)
    (hA4 : P.leftFourthAbsMoment A ≤ (K * α) ^ (2 : ℕ))
    (hB4 : P.rightFourthAbsMoment B ≤ (K * β) ^ (2 : ℕ))
    (hJxTaylor : MooUniformThirdDerivBound (fun z : ℝ => J z y) C₃)
    (hJyTaylor : MooUniformThirdDerivBound (fun z : ℝ => J x z) C₃)
    (hstrongX :
      StrongConcaveOn (Set.Icc lx rx) c₀ (fun z : ℝ => J z y))
    (hstrongY :
      StrongConcaveOn (Set.Icc ly ry) c₀ (fun z : ℝ => J x z))
    (hx_mem : x ∈ Set.Icc lx rx)
    (hy_mem : y ∈ Set.Icc ly ry)
    (hA_range : ∀ u : X, x + A u ∈ Set.Icc lx rx)
    (hB_range : ∀ v : Y, y + B v ∈ Set.Icc ly ry)
    (hmixedTaylor : YMixedTaylorControl J x y Jxy C₃) :
    P.avg (fun xy : X × Y => J (x + A xy.1) (y + B xy.2))
      ≤ J x y +
        oneCoordinateReplacementConstant C₃ K c₀ (JxyBound * ρ) *
          commonInfluenceError α β := by
  exact
    P.pairOneCoordinateReplacement_le_of_maxCorr_scalarTaylorStrongConcavity_fourthMoment
      (J := J) (x := x) (y := y) (A := A) (B := B)
      (lx := lx) (rx := rx) (ly := ly) (ry := ry)
      (Jxy := Jxy) (JxyBound := JxyBound) (ρ := ρ)
      (α := α) (β := β) (cov := cov) (C₃ := C₃) (K := K) (c₀ := c₀)
      hmax hα hβ hK hc₀ hJxyBound hρ
      hAmean hBmean hA2 hB2 hcov hJxy hJxy_le hmatrix hA4 hB4
      hJxTaylor hJyTaylor hstrongX hstrongY hx_mem hy_mem hA_range hB_range
      (fun xy =>
        mixedSecondDifference_le_of_yMixedTaylorControl
          (J := J) (x := x) (y := y) (Jxy := Jxy) (C := C₃)
          (a := A xy.1) (b := B xy.2) hmixedTaylor)

end

end

end
end UniqueGames
