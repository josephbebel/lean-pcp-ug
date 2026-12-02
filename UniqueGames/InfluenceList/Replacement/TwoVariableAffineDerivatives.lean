import UniqueGames.InfluenceList.Replacement.Scalar.AffineDerivatives
import UniqueGames.InfluenceList.Replacement.MixedPartialBounds

/-!
# Two-variable affine changes of mixed derivative bounds

The regularized Borell comparison function has the form
`affineComparison J a s = (x, y) ↦ J (a + s x) (a + s y)`. This file proves how the derivative
hypotheses of the mixed Taylor argument change under this substitution: section derivatives of
order `k` pick up a factor `s^k`, so third-partial bounds scale by
`affineThirdDerivativeScale s C = s² |s| C`, the mixed coefficient `Jxy` becomes `s² Jxy`, and
`XMixedPartialControl` / `YMixedPartialControl` for `J` at `(a + s x, a + s y)` give the same
controls for `affineComparison J a s` at `(x, y)`.
-/

namespace UniqueGames
section

noncomputable section

/-- Affine composition in both coordinates of a two-variable comparison map. -/
def affineComparison (J : ℝ → ℝ → ℝ) (a s x y : ℝ) : ℝ :=
  J (a + s * x) (a + s * y)

/--
The bound `s² |s| C` on a third mixed partial of `affineComparison J a s`, given the bound `C`
for `J`.
-/
def affineThirdDerivativeScale (s C : ℝ) : ℝ :=
  |s ^ (2 : ℕ)| * (|s| * C)

theorem affineComparison_xSection_contDiff
    (J : ℝ → ℝ → ℝ) {a s v : ℝ}
    (hsec : ContDiff ℝ 2 (fun z : ℝ => J z (a + s * v))) :
    ContDiff ℝ 2 (fun u : ℝ => affineComparison J a s u v) := by
  exact hsec.comp (contDiff_const.add (contDiff_const.mul contDiff_id))

theorem affineComparison_ySection_contDiff
    (J : ℝ → ℝ → ℝ) {a s u : ℝ}
    (hsec : ContDiff ℝ 2 (fun z : ℝ => J (a + s * u) z)) :
    ContDiff ℝ 2 (fun v : ℝ => affineComparison J a s u v) := by
  exact hsec.comp (contDiff_const.add (contDiff_const.mul contDiff_id))

/--
If `z ↦ J z (a + s y)` has third derivative bounded by `C`, then `u ↦ J (a + s u) (a + s y)` has
third derivative bounded by `|s³| C`.
-/
theorem affineComparison_xSection_thirdDerivBound
    (J : ℝ → ℝ → ℝ) {a s y C : ℝ}
    (hsec : MooUniformThirdDerivBound (fun z : ℝ => J z (a + s * y)) C) :
    MooUniformThirdDerivBound
      (fun u : ℝ => affineComparison J a s u y) (|s ^ (3 : ℕ)| * C) := by
  simpa [affineComparison] using
    (mooUniformThirdDerivBound_affine_comp
      (φ := fun z : ℝ => J z (a + s * y)) (a := a) (s := s) hsec)

/--
If `z ↦ J (a + s x) z` has third derivative bounded by `C`, then `v ↦ J (a + s x) (a + s v)` has
third derivative bounded by `|s³| C`.
-/
theorem affineComparison_ySection_thirdDerivBound
    (J : ℝ → ℝ → ℝ) {a s x C : ℝ}
    (hsec : MooUniformThirdDerivBound (fun z : ℝ => J (a + s * x) z) C) :
    MooUniformThirdDerivBound
      (fun v : ℝ => affineComparison J a s x v) (|s ^ (3 : ℕ)| * C) := by
  simpa [affineComparison] using
    (mooUniformThirdDerivBound_affine_comp
      (φ := fun z : ℝ => J (a + s * x) z) (a := a) (s := s) hsec)

/-- Second derivatives in the first coordinate scale by the square of the affine slope. -/
theorem xSecondSection_affineComparison
    (J : ℝ → ℝ → ℝ) {a s u v : ℝ}
    (hsec : ContDiff ℝ 2 (fun z : ℝ => J z (a + s * v))) :
    xSecondSection (affineComparison J a s) u v =
      s ^ (2 : ℕ) * xSecondSection J (a + s * u) (a + s * v) := by
  unfold xSecondSection affineComparison
  have hshift_cont :
      ContDiff ℝ 2 (fun w : ℝ => J (a + w) (a + s * v)) := by
    exact hsec.comp (contDiff_const.add contDiff_id)
  have hscale :=
    congrFun
      (iteratedDeriv_comp_const_mul
        (𝕜 := ℝ) (n := 2)
        (f := fun w : ℝ => J (a + w) (a + s * v))
        hshift_cont s) u
  have hshift :=
    congrFun
      (iteratedDeriv_comp_const_add
        (𝕜 := ℝ) (n := 2)
        (f := fun z : ℝ => J z (a + s * v)) a) (s * u)
  rw [hscale, hshift]

/-- Second derivatives in the second coordinate scale by the square of the affine slope. -/
theorem ySecondSection_affineComparison
    (J : ℝ → ℝ → ℝ) {a s u v : ℝ}
    (hsec : ContDiff ℝ 2 (fun z : ℝ => J (a + s * u) z)) :
    ySecondSection (affineComparison J a s) u v =
      s ^ (2 : ℕ) * ySecondSection J (a + s * u) (a + s * v) := by
  unfold ySecondSection affineComparison
  have hshift_cont :
      ContDiff ℝ 2 (fun w : ℝ => J (a + s * u) (a + w)) := by
    exact hsec.comp (contDiff_const.add contDiff_id)
  have hscale :=
    congrFun
      (iteratedDeriv_comp_const_mul
        (𝕜 := ℝ) (n := 2)
        (f := fun w : ℝ => J (a + s * u) (a + w))
        hshift_cont s) v
  have hshift :=
    congrFun
      (iteratedDeriv_comp_const_add
        (𝕜 := ℝ) (n := 2)
        (f := fun z : ℝ => J (a + s * u) z) a) (s * v)
  rw [hscale, hshift]

/--
If `J_xx ≤ -c` along the line `{(a + s u, a + s y)}`, then the second `u`-derivative of
`affineComparison J a s` at height `y` is at most `-s² c`.
-/
theorem affineComparison_xSecondSection_upper
    (J : ℝ → ℝ → ℝ) {a s y c : ℝ}
    (hsec : ContDiff ℝ 2 (fun z : ℝ => J z (a + s * y)))
    (hupper :
      ∀ u : ℝ, xSecondSection J (a + s * u) (a + s * y) ≤ -c) :
    ∀ u : ℝ,
      iteratedDeriv 2 (fun w : ℝ => affineComparison J a s w y) u
        ≤ -(s ^ (2 : ℕ) * c) := by
  intro u
  have hscale :=
    xSecondSection_affineComparison
      (J := J) (a := a) (s := s) (u := u) (v := y) hsec
  have hs2 : 0 ≤ s ^ (2 : ℕ) := sq_nonneg s
  have hmul :
      s ^ (2 : ℕ) * xSecondSection J (a + s * u) (a + s * y)
        ≤ s ^ (2 : ℕ) * (-c) :=
    mul_le_mul_of_nonneg_left (hupper u) hs2
  change xSecondSection (affineComparison J a s) u y ≤ -(s ^ (2 : ℕ) * c)
  rw [hscale]
  simpa [mul_neg] using hmul

/--
If `J_yy ≤ -c` along the line `{(a + s x, a + s v)}`, then the second `v`-derivative of
`affineComparison J a s` at abscissa `x` is at most `-s² c`.
-/
theorem affineComparison_ySecondSection_upper
    (J : ℝ → ℝ → ℝ) {a s x c : ℝ}
    (hsec : ContDiff ℝ 2 (fun z : ℝ => J (a + s * x) z))
    (hupper :
      ∀ v : ℝ, ySecondSection J (a + s * x) (a + s * v) ≤ -c) :
    ∀ v : ℝ,
      iteratedDeriv 2 (fun w : ℝ => affineComparison J a s x w) v
        ≤ -(s ^ (2 : ℕ) * c) := by
  intro v
  have hscale :=
    ySecondSection_affineComparison
      (J := J) (a := a) (s := s) (u := x) (v := v) hsec
  have hs2 : 0 ≤ s ^ (2 : ℕ) := sq_nonneg s
  have hmul :
      s ^ (2 : ℕ) * ySecondSection J (a + s * x) (a + s * v)
        ≤ s ^ (2 : ℕ) * (-c) :=
    mul_le_mul_of_nonneg_left (hupper v) hs2
  change ySecondSection (affineComparison J a s) x v ≤ -(s ^ (2 : ℕ) * c)
  rw [hscale]
  simpa [mul_neg] using hmul

/--
`xMixedDerivativeIncrement` of `affineComparison J a s` at `(x, y)` with increment `b` equals
`s` times that of `J` at `(a + s x, a + s y)` with increment `s b`.
-/
theorem xMixedDerivativeIncrement_affineComparison
    (J : ℝ → ℝ → ℝ) {a s x y b : ℝ} :
    xMixedDerivativeIncrement (affineComparison J a s) x y b =
      s * xMixedDerivativeIncrement J (a + s * x) (a + s * y) (s * b) := by
  unfold xMixedDerivativeIncrement affineComparison
  let f : ℝ → ℝ :=
    fun z : ℝ => J z (a + s * (y + b)) - J z (a + s * y)
  have hscale :=
    deriv_comp_mul_left s (fun w : ℝ => f (a + w)) x
  have hshift :=
    deriv_comp_const_add (f := f) (a := a) (x := s * x)
  rw [hscale, hshift]
  have hyb : a + s * (y + b) = a + s * y + s * b := by ring
  simp [f, hyb]

/--
`yMixedDerivativeIncrement` of `affineComparison J a s` at `(x, y)` with increment `da` equals
`s` times that of `J` at `(a + s x, a + s y)` with increment `s da`.
-/
theorem yMixedDerivativeIncrement_affineComparison
    (J : ℝ → ℝ → ℝ) {a s x y da : ℝ} :
    yMixedDerivativeIncrement (affineComparison J a s) x y da =
      s * yMixedDerivativeIncrement J (a + s * x) (a + s * y) (s * da) := by
  unfold yMixedDerivativeIncrement affineComparison
  let f : ℝ → ℝ :=
    fun z : ℝ => J (a + s * (x + da)) z - J (a + s * x) z
  have hscale :=
    deriv_comp_mul_left s (fun w : ℝ => f (a + w)) y
  have hshift :=
    deriv_comp_const_add (f := f) (a := a) (x := s * y)
  rw [hscale, hshift]
  have hxa : a + s * (x + da) = a + s * x + s * da := by ring
  simp [f, hxa]

/--
If `v ↦ ∂ₓₓJ(u, v)` is `C`-Lipschitz (as a uniform first-derivative bound) for every `u`, then the
same holds for `affineComparison J a s` with constant `affineThirdDerivativeScale s C`.
-/
theorem affineComparison_xSecond_lipschitz_y
    (J : ℝ → ℝ → ℝ) {a s C : ℝ}
    (hsec : ∀ v : ℝ, ContDiff ℝ 2 (fun z : ℝ => J z (a + s * v)))
    (hlip :
      ∀ u : ℝ, MooUniformFirstDerivBound (fun v : ℝ => xSecondSection J u v) C) :
    ∀ u : ℝ,
      MooUniformFirstDerivBound
        (fun v : ℝ => xSecondSection (affineComparison J a s) u v)
        (affineThirdDerivativeScale s C) := by
  intro u
  let base : ℝ → ℝ := fun v : ℝ => xSecondSection J (a + s * u) v
  have hbase : MooUniformFirstDerivBound base C :=
    hlip (a + s * u)
  have hcomp :
      MooUniformFirstDerivBound (fun v : ℝ => base (a + s * v)) (|s| * C) :=
    mooUniformFirstDerivBound_affine_comp (φ := base) (a := a) (s := s) hbase
  have hscaled :
      MooUniformFirstDerivBound
        (fun v : ℝ => s ^ (2 : ℕ) * base (a + s * v))
        (affineThirdDerivativeScale s C) := by
    simpa [affineThirdDerivativeScale] using
      (mooUniformFirstDerivBound_const_mul
        (φ := fun v : ℝ => base (a + s * v))
        (M := |s| * C) (c := s ^ (2 : ℕ)) hcomp)
  have hfun :
      (fun v : ℝ => xSecondSection (affineComparison J a s) u v) =
        fun v : ℝ => s ^ (2 : ℕ) * base (a + s * v) := by
    funext v
    rw [xSecondSection_affineComparison J (a := a) (s := s) (u := u) (v := v) (hsec v)]
  rw [hfun]
  exact hscaled

/--
`XMixedDerivativeVariationControl` for `J` at `(a + s x, a + s y)` with coefficient `Jxy` and
constant `C` gives it for `affineComparison J a s` at `(x, y)` with coefficient `s² Jxy` and
constant `affineThirdDerivativeScale s C`.
-/
theorem affineComparison_xMixedDerivativeVariationControl
    (J : ℝ → ℝ → ℝ) {a s x y Jxy C : ℝ}
    (hcontrol :
      XMixedDerivativeVariationControl J (a + s * x) (a + s * y) Jxy C) :
    XMixedDerivativeVariationControl
      (affineComparison J a s) x y (s ^ (2 : ℕ) * Jxy)
      (affineThirdDerivativeScale s C) where
  second_deriv_bound := by
    let φ : ℝ → ℝ :=
      fun b : ℝ => xMixedDerivativeIncrement J (a + s * x) (a + s * y) b
    let ψ : ℝ → ℝ := fun b : ℝ => φ (0 + s * b)
    have hcomp :
        MooUniformSecondDerivBound ψ (s ^ (2 : ℕ) * C) :=
      mooUniformSecondDerivBound_affine_comp
        (φ := φ) (a := 0) (s := s) hcontrol.second_deriv_bound
    have hscaled :
        MooUniformSecondDerivBound
          (fun b : ℝ => s * ψ b) (affineThirdDerivativeScale s C) := by
      have hscale_eq :
          |s| * (s ^ (2 : ℕ) * C) = affineThirdDerivativeScale s C := by
        unfold affineThirdDerivativeScale
        rw [abs_of_nonneg (sq_nonneg s)]
        ring
      simpa [hscale_eq] using
        (mooUniformSecondDerivBound_const_mul
          (φ := ψ) (M := s ^ (2 : ℕ) * C) (c := s) hcomp)
    have hfun :
        (fun b : ℝ =>
          xMixedDerivativeIncrement (affineComparison J a s) x y b) =
          fun b : ℝ => s * ψ b := by
      funext b
      rw [xMixedDerivativeIncrement_affineComparison J
        (a := a) (s := s) (x := x) (y := y) (b := b)]
      simp [φ, ψ]
    rw [hfun]
    exact hscaled
  zero_increment := by
    rw [xMixedDerivativeIncrement_affineComparison J
      (a := a) (s := s) (x := x) (y := y) (b := 0)]
    simp [hcontrol.zero_increment]
  deriv_at_zero := by
    let φ : ℝ → ℝ :=
      fun b : ℝ => xMixedDerivativeIncrement J (a + s * x) (a + s * y) b
    let ψ : ℝ → ℝ := fun b : ℝ => φ (0 + s * b)
    have hcomp :
        MooUniformSecondDerivBound ψ (s ^ (2 : ℕ) * C) :=
      mooUniformSecondDerivBound_affine_comp
        (φ := φ) (a := 0) (s := s) hcontrol.second_deriv_bound
    have hψdiff : DifferentiableAt ℝ ψ 0 :=
      (hcomp.contDiff.differentiable (by norm_num)).differentiableAt
    have hψderiv : deriv ψ 0 = s * deriv φ 0 := by
      unfold ψ
      have hscale :=
        deriv_comp_mul_left s (fun w : ℝ => φ (0 + w)) 0
      have hshift :=
        deriv_comp_const_add (f := φ) (a := 0) (x := s * 0)
      rw [hscale, hshift]
      simp
    have hfun :
        (fun b : ℝ =>
          xMixedDerivativeIncrement (affineComparison J a s) x y b) =
          fun b : ℝ => s * ψ b := by
      funext b
      rw [xMixedDerivativeIncrement_affineComparison J
        (a := a) (s := s) (x := x) (y := y) (b := b)]
      simp [φ, ψ]
    rw [hfun]
    rw [deriv_const_mul s hψdiff, hψderiv]
    rw [hcontrol.deriv_at_zero]
    ring

/--
If `u ↦ ∂ᵧᵧJ(u, v)` is `C`-Lipschitz (as a uniform first-derivative bound) for every `v`, then the
same holds for `affineComparison J a s` with constant `affineThirdDerivativeScale s C`.
-/
theorem affineComparison_ySecond_lipschitz_x
    (J : ℝ → ℝ → ℝ) {a s C : ℝ}
    (hsec : ∀ u : ℝ, ContDiff ℝ 2 (fun z : ℝ => J (a + s * u) z))
    (hlip :
      ∀ v : ℝ, MooUniformFirstDerivBound (fun u : ℝ => ySecondSection J u v) C) :
    ∀ v : ℝ,
      MooUniformFirstDerivBound
        (fun u : ℝ => ySecondSection (affineComparison J a s) u v)
        (affineThirdDerivativeScale s C) := by
  intro v
  let base : ℝ → ℝ := fun u : ℝ => ySecondSection J u (a + s * v)
  have hbase : MooUniformFirstDerivBound base C :=
    hlip (a + s * v)
  have hcomp :
      MooUniformFirstDerivBound (fun u : ℝ => base (a + s * u)) (|s| * C) :=
    mooUniformFirstDerivBound_affine_comp (φ := base) (a := a) (s := s) hbase
  have hscaled :
      MooUniformFirstDerivBound
        (fun u : ℝ => s ^ (2 : ℕ) * base (a + s * u))
        (affineThirdDerivativeScale s C) := by
    simpa [affineThirdDerivativeScale] using
      (mooUniformFirstDerivBound_const_mul
        (φ := fun u : ℝ => base (a + s * u))
        (M := |s| * C) (c := s ^ (2 : ℕ)) hcomp)
  have hfun :
      (fun u : ℝ => ySecondSection (affineComparison J a s) u v) =
        fun u : ℝ => s ^ (2 : ℕ) * base (a + s * u) := by
    funext u
    rw [ySecondSection_affineComparison J (a := a) (s := s) (u := u) (v := v) (hsec u)]
  rw [hfun]
  exact hscaled

/--
`YMixedDerivativeVariationControl` for `J` at `(a + s x, a + s y)` with coefficient `Jxy` and
constant `C` gives it for `affineComparison J a s` at `(x, y)` with coefficient `s² Jxy` and
constant `affineThirdDerivativeScale s C`.
-/
theorem affineComparison_yMixedDerivativeVariationControl
    (J : ℝ → ℝ → ℝ) {a s x y Jxy C : ℝ}
    (hcontrol :
      YMixedDerivativeVariationControl J (a + s * x) (a + s * y) Jxy C) :
    YMixedDerivativeVariationControl
      (affineComparison J a s) x y (s ^ (2 : ℕ) * Jxy)
      (affineThirdDerivativeScale s C) where
  second_deriv_bound := by
    let φ : ℝ → ℝ :=
      fun da : ℝ => yMixedDerivativeIncrement J (a + s * x) (a + s * y) da
    let ψ : ℝ → ℝ := fun da : ℝ => φ (0 + s * da)
    have hcomp :
        MooUniformSecondDerivBound ψ (s ^ (2 : ℕ) * C) :=
      mooUniformSecondDerivBound_affine_comp
        (φ := φ) (a := 0) (s := s) hcontrol.second_deriv_bound
    have hscaled :
        MooUniformSecondDerivBound
          (fun da : ℝ => s * ψ da) (affineThirdDerivativeScale s C) := by
      have hscale_eq :
          |s| * (s ^ (2 : ℕ) * C) = affineThirdDerivativeScale s C := by
        unfold affineThirdDerivativeScale
        rw [abs_of_nonneg (sq_nonneg s)]
        ring
      simpa [hscale_eq] using
        (mooUniformSecondDerivBound_const_mul
          (φ := ψ) (M := s ^ (2 : ℕ) * C) (c := s) hcomp)
    have hfun :
        (fun da : ℝ =>
          yMixedDerivativeIncrement (affineComparison J a s) x y da) =
          fun da : ℝ => s * ψ da := by
      funext da
      rw [yMixedDerivativeIncrement_affineComparison J
        (a := a) (s := s) (x := x) (y := y) (da := da)]
      simp [φ, ψ]
    rw [hfun]
    exact hscaled
  zero_increment := by
    rw [yMixedDerivativeIncrement_affineComparison J
      (a := a) (s := s) (x := x) (y := y) (da := 0)]
    simp [hcontrol.zero_increment]
  deriv_at_zero := by
    let φ : ℝ → ℝ :=
      fun da : ℝ => yMixedDerivativeIncrement J (a + s * x) (a + s * y) da
    let ψ : ℝ → ℝ := fun da : ℝ => φ (0 + s * da)
    have hcomp :
        MooUniformSecondDerivBound ψ (s ^ (2 : ℕ) * C) :=
      mooUniformSecondDerivBound_affine_comp
        (φ := φ) (a := 0) (s := s) hcontrol.second_deriv_bound
    have hψdiff : DifferentiableAt ℝ ψ 0 :=
      (hcomp.contDiff.differentiable (by norm_num)).differentiableAt
    have hψderiv : deriv ψ 0 = s * deriv φ 0 := by
      unfold ψ
      have hscale :=
        deriv_comp_mul_left s (fun w : ℝ => φ (0 + w)) 0
      have hshift :=
        deriv_comp_const_add (f := φ) (a := 0) (x := s * 0)
      rw [hscale, hshift]
      simp
    have hfun :
        (fun da : ℝ =>
          yMixedDerivativeIncrement (affineComparison J a s) x y da) =
          fun da : ℝ => s * ψ da := by
      funext da
      rw [yMixedDerivativeIncrement_affineComparison J
        (a := a) (s := s) (x := x) (y := y) (da := da)]
      simp [φ, ψ]
    rw [hfun]
    rw [deriv_const_mul s hψdiff, hψderiv]
    rw [hcontrol.deriv_at_zero]
    ring

/--
`XMixedPartialControl` for `J` at `(a + s x, a + s y)` with coefficient `Jxy` and constant `C`
gives `XMixedPartialControl` for `affineComparison J a s` at `(x, y)` with coefficient `s² Jxy`
and constant `affineThirdDerivativeScale s C`.
-/
theorem affineComparison_xMixedPartialControl
    (J : ℝ → ℝ → ℝ) {a s x y Jxy C : ℝ}
    (hcontrol : XMixedPartialControl J (a + s * x) (a + s * y) Jxy C) :
    XMixedPartialControl
      (affineComparison J a s) x y (s ^ (2 : ℕ) * Jxy)
      (affineThirdDerivativeScale s C) where
  section_contDiff := by
    intro b
    have hbase := hcontrol.section_contDiff (s * b)
    have hcoord : a + s * (y + b) = a + s * y + s * b := by ring
    exact affineComparison_xSection_contDiff
      (J := J) (a := a) (s := s) (v := y + b)
      (by simpa [hcoord] using hbase)
  base_contDiff := by
    exact affineComparison_xSection_contDiff
      (J := J) (a := a) (s := s) (v := y)
      hcontrol.base_contDiff
  xSecond_lipschitz_y := by
    have hsec :
        ∀ v : ℝ, ContDiff ℝ 2 (fun z : ℝ => J z (a + s * v)) := by
      intro v
      have hbase := hcontrol.section_contDiff (s * (v - y))
      have hcoord : a + s * v = a + s * y + s * (v - y) := by ring
      simpa [hcoord] using hbase
    exact affineComparison_xSecond_lipschitz_y
      (J := J) (a := a) (s := s) (C := C)
      hsec hcontrol.xSecond_lipschitz_y
  derivative_variation :=
    affineComparison_xMixedDerivativeVariationControl
      (J := J) (a := a) (s := s) (x := x) (y := y)
      (Jxy := Jxy) (C := C) hcontrol.derivative_variation

/--
`YMixedPartialControl` for `J` at `(a + s x, a + s y)` with coefficient `Jxy` and constant `C`
gives `YMixedPartialControl` for `affineComparison J a s` at `(x, y)` with coefficient `s² Jxy`
and constant `affineThirdDerivativeScale s C`.
-/
theorem affineComparison_yMixedPartialControl
    (J : ℝ → ℝ → ℝ) {a s x y Jxy C : ℝ}
    (hcontrol : YMixedPartialControl J (a + s * x) (a + s * y) Jxy C) :
    YMixedPartialControl
      (affineComparison J a s) x y (s ^ (2 : ℕ) * Jxy)
      (affineThirdDerivativeScale s C) where
  section_contDiff := by
    intro da
    have hbase := hcontrol.section_contDiff (s * da)
    have hcoord : a + s * (x + da) = a + s * x + s * da := by ring
    exact affineComparison_ySection_contDiff
      (J := J) (a := a) (s := s) (u := x + da)
      (by simpa [hcoord] using hbase)
  base_contDiff := by
    exact affineComparison_ySection_contDiff
      (J := J) (a := a) (s := s) (u := x)
      hcontrol.base_contDiff
  ySecond_lipschitz_x := by
    have hsec :
        ∀ u : ℝ, ContDiff ℝ 2 (fun z : ℝ => J (a + s * u) z) := by
      intro u
      have hbase := hcontrol.section_contDiff (s * (u - x))
      have hcoord : a + s * u = a + s * x + s * (u - x) := by ring
      simpa [hcoord] using hbase
    exact affineComparison_ySecond_lipschitz_x
      (J := J) (a := a) (s := s) (C := C)
      hsec hcontrol.ySecond_lipschitz_x
  derivative_variation :=
    affineComparison_yMixedDerivativeVariationControl
      (J := J) (a := a) (s := s) (x := x) (y := y)
      (Jxy := Jxy) (C := C) hcontrol.derivative_variation

end

end
end UniqueGames
