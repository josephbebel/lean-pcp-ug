import UniqueGames.InfluenceList.Replacement.MixedTaylor
import UniqueGames.InfluenceList.Replacement.Scalar.Derivatives

/-!
# Mixed partial bounds for one-coordinate replacement

The mixed second difference of the regularized Gaussian comparison function is controlled by
bounded third partials.  This file proves the intermediate step: Lipschitz control of the
relevant second-partial sections implies the analytic controls used in
`UniqueGames.InfluenceList.Replacement.MixedTaylor`.
-/

namespace UniqueGames
section

noncomputable section

/-- Second derivative in the first coordinate, as a named section. -/
def xSecondSection (J : ℝ → ℝ → ℝ) (u v : ℝ) : ℝ :=
  iteratedDeriv 2 (fun z : ℝ => J z v) u

/-- Second derivative in the second coordinate, as a named section. -/
def ySecondSection (J : ℝ → ℝ → ℝ) (u v : ℝ) : ℝ :=
  iteratedDeriv 2 (fun z : ℝ => J u z) v

/--
If `v ↦ ∂ₓₓJ(u,v)` is uniformly Lipschitz with constant `C`, then the second
`x`-derivative of the `y`-increment section is bounded by `C |b|`.
-/
theorem xIncrementSection_secondDerivBound_of_xSecondSection_lipschitz
    (J : ℝ → ℝ → ℝ) {y C b : ℝ}
    (hcont : ContDiff ℝ 2 (fun u : ℝ => J u (y + b) - J u y))
    (hsecond :
      ∀ u : ℝ,
        iteratedDeriv 2 (fun z : ℝ => J z (y + b) - J z y) u =
          xSecondSection J u (y + b) - xSecondSection J u y)
    (hlip :
      ∀ u : ℝ, MooUniformFirstDerivBound (fun v : ℝ => xSecondSection J u v) C) :
    MooUniformSecondDerivBound (fun u : ℝ => J u (y + b) - J u y) (C * |b|) where
  contDiff := hcont
  bound := by
    intro u
    have h :=
      abs_sub_le_of_firstDerivBound
        (φ := fun v : ℝ => xSecondSection J u v)
        (x := y) (δ := b) (M := C) (hlip u)
    rwa [hsecond u]

/--
Symmetric Lipschitz-to-second-derivative bound for the `x`-increment section.
-/
theorem yIncrementSection_secondDerivBound_of_ySecondSection_lipschitz
    (J : ℝ → ℝ → ℝ) {x C a : ℝ}
    (hcont : ContDiff ℝ 2 (fun v : ℝ => J (x + a) v - J x v))
    (hsecond :
      ∀ v : ℝ,
        iteratedDeriv 2 (fun z : ℝ => J (x + a) z - J x z) v =
          ySecondSection J (x + a) v - ySecondSection J x v)
    (hlip :
      ∀ v : ℝ, MooUniformFirstDerivBound (fun u : ℝ => ySecondSection J u v) C) :
    MooUniformSecondDerivBound (fun v : ℝ => J (x + a) v - J x v) (C * |a|) where
  contDiff := hcont
  bound := by
    intro v
    have h :=
      abs_sub_le_of_firstDerivBound
        (φ := fun u : ℝ => ySecondSection J u v)
        (x := x) (δ := a) (M := C) (hlip v)
    rwa [hsecond v]

/--
Version of `xIncrementSection_secondDerivBound_of_xSecondSection_lipschitz`
where the second-derivative algebra is discharged from `C²` section
regularity.
-/
theorem xIncrementSection_secondDerivBound_of_contDiff_xSecondSection_lipschitz
    (J : ℝ → ℝ → ℝ) {y C b : ℝ}
    (hplus : ContDiff ℝ 2 (fun u : ℝ => J u (y + b)))
    (hbase : ContDiff ℝ 2 (fun u : ℝ => J u y))
    (hlip :
      ∀ u : ℝ, MooUniformFirstDerivBound (fun v : ℝ => xSecondSection J u v) C) :
    MooUniformSecondDerivBound (fun u : ℝ => J u (y + b) - J u y) (C * |b|) := by
  refine xIncrementSection_secondDerivBound_of_xSecondSection_lipschitz
    (J := J) (y := y) (C := C) (b := b)
    (hplus.sub hbase) ?_ hlip
  intro u
  have hplus_at : ContDiffAt ℝ 2 (fun z : ℝ => J z (y + b)) u :=
    hplus.contDiffAt
  have hbase_at : ContDiffAt ℝ 2 (fun z : ℝ => J z y) u :=
    hbase.contDiffAt
  simpa [xSecondSection] using
    (iteratedDeriv_fun_sub (𝕜 := ℝ) (n := 2)
      (f := fun z : ℝ => J z (y + b))
      (g := fun z : ℝ => J z y)
      hplus_at hbase_at)

/--
Symmetric `C²`-section version for the `y`-increment.
-/
theorem yIncrementSection_secondDerivBound_of_contDiff_ySecondSection_lipschitz
    (J : ℝ → ℝ → ℝ) {x C a : ℝ}
    (hplus : ContDiff ℝ 2 (fun v : ℝ => J (x + a) v))
    (hbase : ContDiff ℝ 2 (fun v : ℝ => J x v))
    (hlip :
      ∀ v : ℝ, MooUniformFirstDerivBound (fun u : ℝ => ySecondSection J u v) C) :
    MooUniformSecondDerivBound (fun v : ℝ => J (x + a) v - J x v) (C * |a|) := by
  refine yIncrementSection_secondDerivBound_of_ySecondSection_lipschitz
    (J := J) (x := x) (C := C) (a := a)
    (hplus.sub hbase) ?_ hlip
  intro v
  have hplus_at : ContDiffAt ℝ 2 (fun z : ℝ => J (x + a) z) v :=
    hplus.contDiffAt
  have hbase_at : ContDiffAt ℝ 2 (fun z : ℝ => J x z) v :=
    hbase.contDiffAt
  simpa [ySecondSection] using
    (iteratedDeriv_fun_sub (𝕜 := ℝ) (n := 2)
      (f := fun z : ℝ => J (x + a) z)
      (g := fun z : ℝ => J x z)
      hplus_at hbase_at)

/--
Concrete partial-derivative data sufficient for the `x`-first mixed analytic control.  The
Lipschitz field is a bound on the third partial `J_xxy`.
-/
structure XMixedPartialControl
    (J : ℝ → ℝ → ℝ) (x y Jxy C : ℝ) : Prop where
  section_contDiff :
    ∀ b : ℝ, ContDiff ℝ 2 (fun u : ℝ => J u (y + b))
  base_contDiff :
    ContDiff ℝ 2 (fun u : ℝ => J u y)
  xSecond_lipschitz_y :
    ∀ u : ℝ, MooUniformFirstDerivBound (fun v : ℝ => xSecondSection J u v) C
  derivative_variation :
    XMixedDerivativeVariationControl J x y Jxy C

/--
Concrete partial-derivative data sufficient for the symmetric `y`-first mixed analytic control.
The Lipschitz field is a bound on the third partial `J_xyy`.
-/
structure YMixedPartialControl
    (J : ℝ → ℝ → ℝ) (x y Jxy C : ℝ) : Prop where
  section_contDiff :
    ∀ a : ℝ, ContDiff ℝ 2 (fun v : ℝ => J (x + a) v)
  base_contDiff :
    ContDiff ℝ 2 (fun v : ℝ => J x v)
  ySecond_lipschitz_x :
    ∀ v : ℝ, MooUniformFirstDerivBound (fun u : ℝ => ySecondSection J u v) C
  derivative_variation :
    YMixedDerivativeVariationControl J x y Jxy C

theorem xMixedAnalyticControl_of_partialControl
    (J : ℝ → ℝ → ℝ) {x y Jxy C : ℝ}
    (hcontrol : XMixedPartialControl J x y Jxy C) :
    XMixedAnalyticControl J x y Jxy C where
  section_second_deriv_bound := by
    intro b
    exact xIncrementSection_secondDerivBound_of_contDiff_xSecondSection_lipschitz
      (J := J) (y := y) (C := C) (b := b)
      (hcontrol.section_contDiff b)
      hcontrol.base_contDiff
      hcontrol.xSecond_lipschitz_y
  derivative_variation := hcontrol.derivative_variation

theorem yMixedAnalyticControl_of_partialControl
    (J : ℝ → ℝ → ℝ) {x y Jxy C : ℝ}
    (hcontrol : YMixedPartialControl J x y Jxy C) :
    YMixedAnalyticControl J x y Jxy C where
  section_second_deriv_bound := by
    intro a
    exact yIncrementSection_secondDerivBound_of_contDiff_ySecondSection_lipschitz
      (J := J) (x := x) (C := C) (a := a)
      (hcontrol.section_contDiff a)
      hcontrol.base_contDiff
      hcontrol.ySecond_lipschitz_x
  derivative_variation := hcontrol.derivative_variation

theorem xMixedTaylorControl_of_partialControl
    (J : ℝ → ℝ → ℝ) {x y Jxy C : ℝ}
    (hcontrol : XMixedPartialControl J x y Jxy C) :
    XMixedTaylorControl J x y Jxy C :=
  xMixedTaylorControl_of_secondDerivControl J
    (xMixedSecondDerivControl_of_analyticControl J
      (xMixedAnalyticControl_of_partialControl J hcontrol))

theorem yMixedTaylorControl_of_partialControl
    (J : ℝ → ℝ → ℝ) {x y Jxy C : ℝ}
    (hcontrol : YMixedPartialControl J x y Jxy C) :
    YMixedTaylorControl J x y Jxy C :=
  yMixedTaylorControl_of_secondDerivControl J
    (yMixedSecondDerivControl_of_analyticControl J
      (yMixedAnalyticControl_of_partialControl J hcontrol))

/--
Mixed second-difference estimate from bounded mixed partials in the `x`-first direction:
`J(x+a, y+b) - J(x+a, y) - J(x, y+b) + J(x, y) ≤ Jxy a b + C (|a|² |b| + |a| |b|²)`.
-/
theorem mixedSecondDifference_le_of_xMixedPartialControl
    (J : ℝ → ℝ → ℝ) {x y Jxy C a b : ℝ}
    (hcontrol : XMixedPartialControl J x y Jxy C) :
    mixedSecondDifference J x y a b
      ≤ Jxy * (a * b) +
        C * (|a| ^ (2 : ℕ) * |b| + |a| * |b| ^ (2 : ℕ)) :=
  mixedSecondDifference_le_of_xMixedTaylorControl
    (J := J) (x := x) (y := y) (Jxy := Jxy) (C := C)
    (a := a) (b := b)
    (xMixedTaylorControl_of_partialControl J hcontrol)

/--
Symmetric mixed second-difference estimate from bounded mixed partials in the `y`-first
direction.
-/
theorem mixedSecondDifference_le_of_yMixedPartialControl
    (J : ℝ → ℝ → ℝ) {x y Jxy C a b : ℝ}
    (hcontrol : YMixedPartialControl J x y Jxy C) :
    mixedSecondDifference J x y a b
      ≤ Jxy * (a * b) +
        C * (|a| ^ (2 : ℕ) * |b| + |a| * |b| ^ (2 : ℕ)) :=
  mixedSecondDifference_le_of_yMixedTaylorControl
    (J := J) (x := x) (y := y) (Jxy := Jxy) (C := C)
    (a := a) (b := b)
    (yMixedTaylorControl_of_partialControl J hcontrol)

end

end
end UniqueGames
