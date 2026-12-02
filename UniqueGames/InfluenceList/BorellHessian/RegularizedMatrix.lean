import UniqueGames.InfluenceList.BorellHessian.InteriorMatrix

/-!
# The Borell Hessian matrix inequality for the regularized function

This file transfers the interior Hessian facts for Borell's `J` through the affine regularization
`x ↦ δ + (1 - 2δ) x`. Each second partial of `J_{ρ,δ}` is `(1 - 2δ)²` times the corresponding
partial of `J` at the regularized point. Consequently, for `0 < δ < 1/2` and `x, y ∈ [0,1]`:

* `borellJRegularized_hessian_quadratic_nonpos`: for `0 ≤ ρ < 1`,
  `Jxx s² + 2 ρ Jxy s t + Jyy t² ≤ 0` for `J = J_{ρ,δ}` and all `s, t`;
* `borellJRegularized_oneCoordJxx_neg`, `borellJRegularized_oneCoordJyy_neg`: for `0 < ρ < 1`,
  `Jxx < 0` and `Jyy < 0`.
-/

namespace UniqueGames
section

open Gaussian

noncomputable section

/-- The slope `1 - 2δ` of the regularizing coordinate map `x ↦ δ + (1 - 2δ) x`. -/
def borellJRegularizedSlope (δ : ℝ) : ℝ :=
  1 - 2 * δ

/-- The mixed partial `∂²J_{ρ,δ}/∂x∂y (x, y)`, written as `(1 - 2δ)²` times the interior value
`borellJInteriorMixedXY` at the regularized point (`borellJRegularizedMixedXY_eq_deriv_of_coord`).
-/
def borellJRegularizedMixedXY (ρ δ x y : ℝ) : ℝ :=
  borellJRegularizedSlope δ ^ (2 : ℕ) *
    borellJInteriorMixedXY
      (borellJRegularizedCoord δ x) (borellJRegularizedCoord δ y) ρ

/-- The regularized coordinate lies in the open interval when `x ∈ [0,1]` and `0 < δ < 1/2`. -/
theorem borellJRegularizedCoord_interior
    {δ x : ℝ}
    (hx : 0 ≤ x ∧ x ≤ 1)
    (hδ_pos : 0 < δ)
    (hδ_lt : δ < 1 / 2) :
    0 < borellJRegularizedCoord δ x ∧ borellJRegularizedCoord δ x < 1 := by
  have hbounds :=
    borellJRegularizedCoord_bounds
      (x := x) hx ⟨le_of_lt hδ_pos, le_of_lt hδ_lt⟩
  exact ⟨lt_of_lt_of_le hδ_pos hbounds.2.2.1,
    lt_of_le_of_lt hbounds.2.2.2 (by linarith)⟩

theorem borellJRegularizedCoord_hasDerivAt
    (δ x : ℝ) :
    HasDerivAt (fun u : ℝ => borellJRegularizedCoord δ u)
      (borellJRegularizedSlope δ) x := by
  simpa [borellJRegularizedCoord, borellJRegularizedSlope] using
    ((hasDerivAt_id x).const_mul (borellJRegularizedSlope δ)).const_add δ

/-- The partial derivative `∂J_{ρ,δ}/∂x`, at points whose regularized coordinates lie in `(0, 1)`.
-/
theorem borellJRegularized_partial_x_formula_of_coord
    {ρ δ x y : ℝ}
    (hρ : |ρ| < 1)
    (hcx :
      0 < borellJRegularizedCoord δ x ∧
        borellJRegularizedCoord δ x < 1)
    (hcy :
      0 < borellJRegularizedCoord δ y ∧
        borellJRegularizedCoord δ y < 1) :
    deriv (fun u : ℝ => borellJRegularized ρ δ u y) x =
      borellJRegularizedSlope δ *
        stdNormalCDF
          ((stdNormalQuantile (borellJRegularizedCoord δ y) -
              ρ * stdNormalQuantile (borellJRegularizedCoord δ x)) /
            Real.sqrt (1 - ρ ^ (2 : ℕ))) := by
  have hbase :=
    borellJ_hasDerivAt_x
      (borellJRegularizedCoord δ x) (borellJRegularizedCoord δ y) ρ
      hρ hcx hcy
  have hcoord := borellJRegularizedCoord_hasDerivAt δ x
  have hcomp := hbase.comp x hcoord
  change
    deriv (((fun z : ℝ => borellJ z (borellJRegularizedCoord δ y) ρ) ∘
      fun u : ℝ => borellJRegularizedCoord δ u)) x =
      borellJRegularizedSlope δ *
        stdNormalCDF
          ((stdNormalQuantile (borellJRegularizedCoord δ y) -
              ρ * stdNormalQuantile (borellJRegularizedCoord δ x)) /
            Real.sqrt (1 - ρ ^ (2 : ℕ)))
  simpa [Function.comp_def, borellJRegularizedCoord, borellJRegularizedSlope,
    mul_comm, mul_left_comm, mul_assoc] using hcomp.deriv

/-- The partial derivative `∂J_{ρ,δ}/∂y`, at points whose regularized coordinates lie in `(0, 1)`.
-/
theorem borellJRegularized_partial_y_formula_of_coord
    {ρ δ x y : ℝ}
    (hρ : |ρ| < 1)
    (hcx :
      0 < borellJRegularizedCoord δ x ∧
        borellJRegularizedCoord δ x < 1)
    (hcy :
      0 < borellJRegularizedCoord δ y ∧
        borellJRegularizedCoord δ y < 1) :
    deriv (fun v : ℝ => borellJRegularized ρ δ x v) y =
      borellJRegularizedSlope δ *
        stdNormalCDF
          ((stdNormalQuantile (borellJRegularizedCoord δ x) -
              ρ * stdNormalQuantile (borellJRegularizedCoord δ y)) /
            Real.sqrt (1 - ρ ^ (2 : ℕ))) := by
  have hbase :=
    borellJ_hasDerivAt_y
      (borellJRegularizedCoord δ x) (borellJRegularizedCoord δ y) ρ
      hρ hcx hcy
  have hcoord := borellJRegularizedCoord_hasDerivAt δ y
  have hcomp := hbase.comp y hcoord
  change
    deriv (((fun z : ℝ => borellJ (borellJRegularizedCoord δ x) z ρ) ∘
      fun v : ℝ => borellJRegularizedCoord δ v)) y =
      borellJRegularizedSlope δ *
        stdNormalCDF
          ((stdNormalQuantile (borellJRegularizedCoord δ x) -
              ρ * stdNormalQuantile (borellJRegularizedCoord δ y)) /
            Real.sqrt (1 - ρ ^ (2 : ℕ)))
  simpa [Function.comp_def, borellJRegularizedCoord, borellJRegularizedSlope,
    mul_comm, mul_left_comm, mul_assoc] using hcomp.deriv

theorem eventually_borellJRegularizedCoord_interior
    {δ x : ℝ}
    (hcx :
      0 < borellJRegularizedCoord δ x ∧
        borellJRegularizedCoord δ x < 1) :
    ∀ᶠ u in nhds x,
      0 < borellJRegularizedCoord δ u ∧
        borellJRegularizedCoord δ u < 1 := by
  have hcoord_cont :
      ContinuousAt (fun u : ℝ => borellJRegularizedCoord δ u) x := by
    unfold borellJRegularizedCoord
    fun_prop
  exact hcoord_cont.preimage_mem_nhds (IsOpen.mem_nhds isOpen_Ioo hcx)

/-- `∂²J_{ρ,δ}/∂x²` equals `(1 - 2δ)²` times `∂²J/∂x²` at the regularized point. -/
theorem borellJRegularized_oneCoordJxx_eq_scale
    {ρ δ x y : ℝ}
    (hρ : |ρ| < 1)
    (hcx :
      0 < borellJRegularizedCoord δ x ∧
        borellJRegularizedCoord δ x < 1)
    (hcy :
      0 < borellJRegularizedCoord δ y ∧
        borellJRegularizedCoord δ y < 1) :
    oneCoordJxx (fun u v : ℝ => borellJRegularized ρ δ u v) x y =
      borellJRegularizedSlope δ ^ (2 : ℕ) *
        oneCoordJxx (borellJComparison ρ)
          (borellJRegularizedCoord δ x) (borellJRegularizedCoord δ y) := by
  let s : ℝ := borellJRegularizedSlope δ
  let cx : ℝ := borellJRegularizedCoord δ x
  let cy : ℝ := borellJRegularizedCoord δ y
  let σ : ℝ := Real.sqrt (1 - ρ ^ (2 : ℕ))
  let inner : ℝ → ℝ :=
    fun u : ℝ =>
      (stdNormalQuantile cy - ρ * stdNormalQuantile (borellJRegularizedCoord δ u)) / σ
  have hcoord := borellJRegularizedCoord_hasDerivAt δ x
  have hquant_base :
      HasDerivAt stdNormalQuantile (gaussianPDF01 (stdNormalQuantile cx))⁻¹ cx :=
    stdNormalQuantile_hasDerivAt hcx.1 hcx.2
  have hquant :
      HasDerivAt (fun u : ℝ => stdNormalQuantile (borellJRegularizedCoord δ u))
        ((gaussianPDF01 (stdNormalQuantile cx))⁻¹ * s) x := by
    change HasDerivAt (stdNormalQuantile ∘ fun u : ℝ => borellJRegularizedCoord δ u)
      ((gaussianPDF01 (stdNormalQuantile cx))⁻¹ * s) x
    simpa [cx, s] using hquant_base.comp x hcoord
  have hnum :
      HasDerivAt
        (fun u : ℝ => stdNormalQuantile cy -
          ρ * stdNormalQuantile (borellJRegularizedCoord δ u))
        (-(ρ * ((gaussianPDF01 (stdNormalQuantile cx))⁻¹ * s))) x := by
    have hneg :
        HasDerivAt
          (fun u : ℝ => -(ρ *
            stdNormalQuantile (borellJRegularizedCoord δ u)))
          (-(ρ * ((gaussianPDF01 (stdNormalQuantile cx))⁻¹ * s))) x := by
      have hfun :
          (fun u : ℝ => -(ρ * stdNormalQuantile (borellJRegularizedCoord δ u))) =
            (-fun u : ℝ => ρ * stdNormalQuantile (borellJRegularizedCoord δ u)) := by
        rfl
      rw [hfun]
      exact (hquant.const_mul ρ).neg
    simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using
      hneg.const_add (stdNormalQuantile cy)
  have hinner :
      HasDerivAt inner
        (-(ρ * ((gaussianPDF01 (stdNormalQuantile cx))⁻¹ * s)) / σ) x := by
    simpa [inner] using hnum.div_const σ
  have hformula :
      HasDerivAt (fun u : ℝ => s * stdNormalCDF (inner u))
        (s *
          (gaussianPDF01 (inner x) *
            (-(ρ * ((gaussianPDF01 (stdNormalQuantile cx))⁻¹ * s)) / σ))) x := by
    exact ((stdNormalCDF_hasDerivAt (inner x)).comp x hinner).const_mul s
  have hnear := eventually_borellJRegularizedCoord_interior hcx
  have heq :
      ∀ᶠ u in nhds x,
        deriv (fun z : ℝ => borellJRegularized ρ δ z y) u =
          s * stdNormalCDF (inner u) := by
    filter_upwards [hnear] with u hu
    simpa [inner, s, cx, cy, σ] using
      (borellJRegularized_partial_x_formula_of_coord
        (ρ := ρ) (δ := δ) (x := u) (y := y) hρ hu hcy)
  have hderiv :
      deriv (fun u : ℝ => deriv (fun z : ℝ => borellJRegularized ρ δ z y) u) x =
        s *
          (gaussianPDF01 (inner x) *
            (-(ρ * ((gaussianPDF01 (stdNormalQuantile cx))⁻¹ * s)) / σ)) :=
    (hformula.congr_of_eventuallyEq heq).deriv
  have hiter :
      oneCoordJxx (fun u v : ℝ => borellJRegularized ρ δ u v) x y =
        deriv (fun u : ℝ => deriv (fun z : ℝ => borellJRegularized ρ δ z y) u) x := by
    simp only [oneCoordJxx, show (2 : ℕ) = 1 + 1 from rfl,
      iteratedDeriv_succ, iteratedDeriv_zero]
  rw [hiter, hderiv, borellJComparison_oneCoordJxx_formula hρ hcx hcy]
  simp [inner, s, cx, cy, σ, borellJRegularizedSlope, mul_comm]
  ring

/-- `∂²J_{ρ,δ}/∂y²` equals `(1 - 2δ)²` times `∂²J/∂y²` at the regularized point. -/
theorem borellJRegularized_oneCoordJyy_eq_scale
    {ρ δ x y : ℝ}
    (hρ : |ρ| < 1)
    (hcx :
      0 < borellJRegularizedCoord δ x ∧
        borellJRegularizedCoord δ x < 1)
    (hcy :
      0 < borellJRegularizedCoord δ y ∧
        borellJRegularizedCoord δ y < 1) :
    oneCoordJyy (fun u v : ℝ => borellJRegularized ρ δ u v) x y =
      borellJRegularizedSlope δ ^ (2 : ℕ) *
        oneCoordJyy (borellJComparison ρ)
          (borellJRegularizedCoord δ x) (borellJRegularizedCoord δ y) := by
  let s : ℝ := borellJRegularizedSlope δ
  let cx : ℝ := borellJRegularizedCoord δ x
  let cy : ℝ := borellJRegularizedCoord δ y
  let σ : ℝ := Real.sqrt (1 - ρ ^ (2 : ℕ))
  let inner : ℝ → ℝ :=
    fun v : ℝ =>
      (stdNormalQuantile cx - ρ * stdNormalQuantile (borellJRegularizedCoord δ v)) / σ
  have hcoord := borellJRegularizedCoord_hasDerivAt δ y
  have hquant_base :
      HasDerivAt stdNormalQuantile (gaussianPDF01 (stdNormalQuantile cy))⁻¹ cy :=
    stdNormalQuantile_hasDerivAt hcy.1 hcy.2
  have hquant :
      HasDerivAt (fun v : ℝ => stdNormalQuantile (borellJRegularizedCoord δ v))
        ((gaussianPDF01 (stdNormalQuantile cy))⁻¹ * s) y := by
    change HasDerivAt (stdNormalQuantile ∘ fun v : ℝ => borellJRegularizedCoord δ v)
      ((gaussianPDF01 (stdNormalQuantile cy))⁻¹ * s) y
    simpa [cy, s] using hquant_base.comp y hcoord
  have hnum :
      HasDerivAt
        (fun v : ℝ => stdNormalQuantile cx -
          ρ * stdNormalQuantile (borellJRegularizedCoord δ v))
        (-(ρ * ((gaussianPDF01 (stdNormalQuantile cy))⁻¹ * s))) y := by
    have hneg :
        HasDerivAt
          (fun v : ℝ => -(ρ *
            stdNormalQuantile (borellJRegularizedCoord δ v)))
          (-(ρ * ((gaussianPDF01 (stdNormalQuantile cy))⁻¹ * s))) y := by
      have hfun :
          (fun v : ℝ => -(ρ * stdNormalQuantile (borellJRegularizedCoord δ v))) =
            (-fun v : ℝ => ρ * stdNormalQuantile (borellJRegularizedCoord δ v)) := by
        rfl
      rw [hfun]
      exact (hquant.const_mul ρ).neg
    simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using
      hneg.const_add (stdNormalQuantile cx)
  have hinner :
      HasDerivAt inner
        (-(ρ * ((gaussianPDF01 (stdNormalQuantile cy))⁻¹ * s)) / σ) y := by
    simpa [inner] using hnum.div_const σ
  have hformula :
      HasDerivAt (fun v : ℝ => s * stdNormalCDF (inner v))
        (s *
          (gaussianPDF01 (inner y) *
            (-(ρ * ((gaussianPDF01 (stdNormalQuantile cy))⁻¹ * s)) / σ))) y := by
    exact ((stdNormalCDF_hasDerivAt (inner y)).comp y hinner).const_mul s
  have hnear := eventually_borellJRegularizedCoord_interior hcy
  have heq :
      ∀ᶠ v in nhds y,
        deriv (fun z : ℝ => borellJRegularized ρ δ x z) v =
          s * stdNormalCDF (inner v) := by
    filter_upwards [hnear] with v hv
    simpa [inner, s, cx, cy, σ] using
      (borellJRegularized_partial_y_formula_of_coord
        (ρ := ρ) (δ := δ) (x := x) (y := v) hρ hcx hv)
  have hderiv :
      deriv (fun v : ℝ => deriv (fun z : ℝ => borellJRegularized ρ δ x z) v) y =
        s *
          (gaussianPDF01 (inner y) *
            (-(ρ * ((gaussianPDF01 (stdNormalQuantile cy))⁻¹ * s)) / σ)) :=
    (hformula.congr_of_eventuallyEq heq).deriv
  have hiter :
      oneCoordJyy (fun u v : ℝ => borellJRegularized ρ δ u v) x y =
        deriv (fun v : ℝ => deriv (fun z : ℝ => borellJRegularized ρ δ x z) v) y := by
    simp only [oneCoordJyy, show (2 : ℕ) = 1 + 1 from rfl,
      iteratedDeriv_succ, iteratedDeriv_zero]
  rw [hiter, hderiv, borellJComparison_oneCoordJyy_formula hρ hcx hcy]
  simp [inner, s, cx, cy, σ, borellJRegularizedSlope, mul_comm]
  ring

/-- `borellJRegularizedMixedXY ρ δ x y` is the mixed partial `∂²J_{ρ,δ}/∂x∂y (x, y)`, at points
whose regularized coordinates lie in `(0, 1)`. -/
theorem borellJRegularizedMixedXY_eq_deriv_of_coord
    {ρ δ x y : ℝ}
    (hρ : |ρ| < 1)
    (hcx :
      0 < borellJRegularizedCoord δ x ∧
        borellJRegularizedCoord δ x < 1)
    (hcy :
      0 < borellJRegularizedCoord δ y ∧
        borellJRegularizedCoord δ y < 1) :
    borellJRegularizedMixedXY ρ δ x y =
      deriv (fun v : ℝ =>
        deriv (fun u : ℝ => borellJRegularized ρ δ u v) x) y := by
  let s : ℝ := borellJRegularizedSlope δ
  let cx : ℝ := borellJRegularizedCoord δ x
  let cy : ℝ := borellJRegularizedCoord δ y
  let σ : ℝ := Real.sqrt (1 - ρ ^ (2 : ℕ))
  let inner : ℝ → ℝ :=
    fun v : ℝ =>
      (stdNormalQuantile (borellJRegularizedCoord δ v) -
          ρ * stdNormalQuantile cx) / σ
  have hcoord := borellJRegularizedCoord_hasDerivAt δ y
  have hquant_base :
      HasDerivAt stdNormalQuantile (gaussianPDF01 (stdNormalQuantile cy))⁻¹ cy :=
    stdNormalQuantile_hasDerivAt hcy.1 hcy.2
  have hquant :
      HasDerivAt (fun v : ℝ => stdNormalQuantile (borellJRegularizedCoord δ v))
        ((gaussianPDF01 (stdNormalQuantile cy))⁻¹ * s) y := by
    change HasDerivAt (stdNormalQuantile ∘ fun v : ℝ => borellJRegularizedCoord δ v)
      ((gaussianPDF01 (stdNormalQuantile cy))⁻¹ * s) y
    simpa [cy, s] using hquant_base.comp y hcoord
  have hinner :
      HasDerivAt inner
        (((gaussianPDF01 (stdNormalQuantile cy))⁻¹ * s) / σ) y := by
    simpa [inner] using (hquant.sub_const (ρ * stdNormalQuantile cx)).div_const σ
  have hformula :
      HasDerivAt (fun v : ℝ => s * stdNormalCDF (inner v))
        (s *
          (gaussianPDF01 (inner y) *
            (((gaussianPDF01 (stdNormalQuantile cy))⁻¹ * s) / σ))) y := by
    exact ((stdNormalCDF_hasDerivAt (inner y)).comp y hinner).const_mul s
  have hnear := eventually_borellJRegularizedCoord_interior hcy
  have heq :
      ∀ᶠ v in nhds y,
        deriv (fun u : ℝ => borellJRegularized ρ δ u v) x =
          s * stdNormalCDF (inner v) := by
    filter_upwards [hnear] with v hv
    simpa [inner, s, cx, cy, σ] using
      (borellJRegularized_partial_x_formula_of_coord
        (ρ := ρ) (δ := δ) (x := x) (y := v) hρ hcx hv)
  have hderiv :
      deriv (fun v : ℝ =>
          deriv (fun u : ℝ => borellJRegularized ρ δ u v) x) y =
        s *
          (gaussianPDF01 (inner y) *
            (((gaussianPDF01 (stdNormalQuantile cy))⁻¹ * s) / σ)) :=
    (hformula.congr_of_eventuallyEq heq).deriv
  rw [hderiv]
  unfold borellJRegularizedMixedXY borellJInteriorMixedXY
  simp [inner, s, cx, cy, σ, borellJRegularizedSlope, mul_comm]
  ring

theorem borellJRegularizedMixedXY_nonneg
    {ρ δ x y : ℝ} (hρ : |ρ| < 1) :
    0 ≤ borellJRegularizedMixedXY ρ δ x y := by
  unfold borellJRegularizedMixedXY
  exact mul_nonneg (sq_nonneg _) (borellJInteriorMixedXY_nonneg hρ)

theorem borellJRegularizedMixedXY_pos
    {ρ δ x y : ℝ}
    (hρ : |ρ| < 1)
    (hδ_lt : δ < 1 / 2) :
    0 < borellJRegularizedMixedXY ρ δ x y := by
  have hslope_pos : 0 < borellJRegularizedSlope δ := by
    unfold borellJRegularizedSlope
    linarith
  unfold borellJRegularizedMixedXY
  exact mul_pos
    (sq_pos_of_ne_zero hslope_pos.ne')
    (borellJInteriorMixedXY_pos hρ)

/-- For `0 < ρ < 1` and `δ < 1/2`, `∂²J_{ρ,δ}/∂x² < 0` at points whose regularized coordinates lie
in `(0, 1)`. -/
theorem borellJRegularized_oneCoordJxx_neg_of_coord
    {ρ δ x y : ℝ}
    (hρ_abs : |ρ| < 1)
    (hρ_pos : 0 < ρ)
    (hδ_lt : δ < 1 / 2)
    (hcx :
      0 < borellJRegularizedCoord δ x ∧
        borellJRegularizedCoord δ x < 1)
    (hcy :
      0 < borellJRegularizedCoord δ y ∧
        borellJRegularizedCoord δ y < 1) :
    oneCoordJxx (fun u v : ℝ => borellJRegularized ρ δ u v) x y < 0 := by
  rw [borellJRegularized_oneCoordJxx_eq_scale hρ_abs hcx hcy]
  have hslope_pos : 0 < borellJRegularizedSlope δ := by
    unfold borellJRegularizedSlope
    linarith
  exact mul_neg_of_pos_of_neg
    (sq_pos_of_ne_zero hslope_pos.ne')
    (borellJComparison_oneCoordJxx_neg hρ_abs hρ_pos hcx hcy)

/-- For `0 < ρ < 1` and `δ < 1/2`, `∂²J_{ρ,δ}/∂y² < 0` at points whose regularized coordinates lie
in `(0, 1)`. -/
theorem borellJRegularized_oneCoordJyy_neg_of_coord
    {ρ δ x y : ℝ}
    (hρ_abs : |ρ| < 1)
    (hρ_pos : 0 < ρ)
    (hδ_lt : δ < 1 / 2)
    (hcx :
      0 < borellJRegularizedCoord δ x ∧
        borellJRegularizedCoord δ x < 1)
    (hcy :
      0 < borellJRegularizedCoord δ y ∧
        borellJRegularizedCoord δ y < 1) :
    oneCoordJyy (fun u v : ℝ => borellJRegularized ρ δ u v) x y < 0 := by
  rw [borellJRegularized_oneCoordJyy_eq_scale hρ_abs hcx hcy]
  have hslope_pos : 0 < borellJRegularizedSlope δ := by
    unfold borellJRegularizedSlope
    linarith
  exact mul_neg_of_pos_of_neg
    (sq_pos_of_ne_zero hslope_pos.ne')
    (borellJComparison_oneCoordJyy_neg hρ_abs hρ_pos hcx hcy)

/-- For `0 < ρ < 1` and `0 < δ < 1/2`, `∂²J_{ρ,δ}/∂x² < 0` on `[0,1]²`. -/
theorem borellJRegularized_oneCoordJxx_neg
    {ρ δ x y : ℝ}
    (hρ_abs : |ρ| < 1)
    (hρ_pos : 0 < ρ)
    (hδ_pos : 0 < δ)
    (hδ_lt : δ < 1 / 2)
    (hx : 0 ≤ x ∧ x ≤ 1)
    (hy : 0 ≤ y ∧ y ≤ 1) :
    oneCoordJxx (fun u v : ℝ => borellJRegularized ρ δ u v) x y < 0 :=
  borellJRegularized_oneCoordJxx_neg_of_coord hρ_abs hρ_pos hδ_lt
    (borellJRegularizedCoord_interior hx hδ_pos hδ_lt)
    (borellJRegularizedCoord_interior hy hδ_pos hδ_lt)

/-- For `0 < ρ < 1` and `0 < δ < 1/2`, `∂²J_{ρ,δ}/∂y² < 0` on `[0,1]²`. -/
theorem borellJRegularized_oneCoordJyy_neg
    {ρ δ x y : ℝ}
    (hρ_abs : |ρ| < 1)
    (hρ_pos : 0 < ρ)
    (hδ_pos : 0 < δ)
    (hδ_lt : δ < 1 / 2)
    (hx : 0 ≤ x ∧ x ≤ 1)
    (hy : 0 ≤ y ∧ y ≤ 1) :
    oneCoordJyy (fun u v : ℝ => borellJRegularized ρ δ u v) x y < 0 :=
  borellJRegularized_oneCoordJyy_neg_of_coord hρ_abs hρ_pos hδ_lt
    (borellJRegularizedCoord_interior hx hδ_pos hδ_lt)
    (borellJRegularizedCoord_interior hy hδ_pos hδ_lt)

/-- The Borell Hessian matrix inequality for `J_{ρ,δ}` (`0 ≤ ρ < 1`) at points whose regularized
coordinates lie in `(0, 1)`: `Jxx s² + 2 ρ Jxy s t + Jyy t² ≤ 0` for all `s, t`. -/
theorem borellJRegularized_hessian_quadratic_nonpos_of_coord
    {ρ δ x y : ℝ}
    (hρ_abs : |ρ| < 1)
    (hρ_nonneg : 0 ≤ ρ)
    (hcx :
      0 < borellJRegularizedCoord δ x ∧
        borellJRegularizedCoord δ x < 1)
    (hcy :
      0 < borellJRegularizedCoord δ y ∧
        borellJRegularizedCoord δ y < 1) :
    ∀ s t : ℝ,
      oneCoordJxx (fun u v : ℝ => borellJRegularized ρ δ u v) x y *
          s ^ (2 : ℕ) +
        2 * ρ * borellJRegularizedMixedXY ρ δ x y * (s * t) +
          oneCoordJyy (fun u v : ℝ => borellJRegularized ρ δ u v) x y *
            t ^ (2 : ℕ) ≤ 0 := by
  intro a b
  let coordX : ℝ := borellJRegularizedCoord δ x
  let coordY : ℝ := borellJRegularizedCoord δ y
  let scale : ℝ := borellJRegularizedSlope δ ^ (2 : ℕ)
  have hbase :=
    borellJComparison_hessian_quadratic_nonpos
      (x := coordX) (y := coordY) (ρ := ρ)
      hρ_abs hρ_nonneg
      (by simpa [coordX] using hcx) (by simpa [coordY] using hcy) a b
  have hscale_nonneg : 0 ≤ scale := by
    exact sq_nonneg _
  have hscaled : scale *
      (oneCoordJxx (borellJComparison ρ) coordX coordY * a ^ (2 : ℕ) +
        2 * ρ * borellJInteriorMixedXY coordX coordY ρ * (a * b) +
          oneCoordJyy (borellJComparison ρ) coordX coordY * b ^ (2 : ℕ)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hscale_nonneg hbase
  rw [borellJRegularized_oneCoordJxx_eq_scale hρ_abs hcx hcy,
    borellJRegularized_oneCoordJyy_eq_scale hρ_abs hcx hcy]
  unfold borellJRegularizedMixedXY
  change scale * oneCoordJxx (borellJComparison ρ) coordX coordY * a ^ (2 : ℕ) +
      2 * ρ * (scale * borellJInteriorMixedXY coordX coordY ρ) * (a * b) +
        scale * oneCoordJyy (borellJComparison ρ) coordX coordY * b ^ (2 : ℕ) ≤ 0
  calc
    scale * oneCoordJxx (borellJComparison ρ) coordX coordY * a ^ (2 : ℕ) +
        2 * ρ * (scale * borellJInteriorMixedXY coordX coordY ρ) * (a * b) +
          scale * oneCoordJyy (borellJComparison ρ) coordX coordY * b ^ (2 : ℕ)
        =
      scale *
        (oneCoordJxx (borellJComparison ρ) coordX coordY * a ^ (2 : ℕ) +
          2 * ρ * borellJInteriorMixedXY coordX coordY ρ * (a * b) +
            oneCoordJyy (borellJComparison ρ) coordX coordY * b ^ (2 : ℕ)) := by
        ring
    _ ≤ 0 := hscaled

/-- The Borell Hessian matrix inequality for `J_{ρ,δ}` on `[0,1]²`: for `0 ≤ ρ < 1`,
`0 < δ < 1/2` and `x, y ∈ [0,1]`, `Jxx s² + 2 ρ Jxy s t + Jyy t² ≤ 0` for all `s, t`. -/
theorem borellJRegularized_hessian_quadratic_nonpos
    {ρ δ x y : ℝ}
    (hρ_abs : |ρ| < 1)
    (hρ_nonneg : 0 ≤ ρ)
    (hδ_pos : 0 < δ)
    (hδ_lt : δ < 1 / 2)
    (hx : 0 ≤ x ∧ x ≤ 1)
    (hy : 0 ≤ y ∧ y ≤ 1) :
    ∀ s t : ℝ,
      oneCoordJxx (fun u v : ℝ => borellJRegularized ρ δ u v) x y *
          s ^ (2 : ℕ) +
        2 * ρ * borellJRegularizedMixedXY ρ δ x y * (s * t) +
          oneCoordJyy (fun u v : ℝ => borellJRegularized ρ δ u v) x y *
            t ^ (2 : ℕ) ≤ 0 :=
  borellJRegularized_hessian_quadratic_nonpos_of_coord
    hρ_abs hρ_nonneg
    (borellJRegularizedCoord_interior hx hδ_pos hδ_lt)
    (borellJRegularizedCoord_interior hy hδ_pos hδ_lt)

end

end
end UniqueGames
