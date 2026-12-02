import UniqueGames.InfluenceList.BorellHessian.CompactStrongConcavity

/-!
# Continuity of the Hessian of the regularized Borell function

This file proves that the second partial derivatives of the regularized Borell function
`J_{ρ,δ}` (`borellJRegularized`) are continuous on `[0,1]²` for `|ρ| < 1` and `0 < δ < 1/2`, using
the explicit interior formulas for `Jxx`, `Jyy` and `Jxy` composed with the affine regularization.
By compactness it deduces, for `0 < ρ < 1`, a single constant `c > 0` with `Jxx ≤ -c` and
`Jyy ≤ -c` on `[0,1]²` (`exists_borellJRegularized_globalStrongConcavityConstant`), and a
positive upper bound for `Jxy` (`exists_borellJRegularizedMixedXY_upperBound`).
-/

namespace UniqueGames
section

open Gaussian

noncomputable section

/-- The explicit interior formula for `∂²J/∂x²` of Borell's function at `(x, y)`, with
`a = Φ⁻¹(x)`, `b = Φ⁻¹(y)` and `φ` the standard Gaussian density:
`φ((b - ρ a) / √(1 - ρ²)) · (-ρ / φ(a)) / √(1 - ρ²)`. -/
def borellJComparisonJxxExplicit (ρ x y : ℝ) : ℝ :=
  gaussianPDF01
      ((stdNormalQuantile y - ρ * stdNormalQuantile x) /
        Real.sqrt (1 - ρ ^ (2 : ℕ))) *
    (-(ρ * (gaussianPDF01 (stdNormalQuantile x))⁻¹) /
      Real.sqrt (1 - ρ ^ (2 : ℕ)))

/-- The explicit interior formula for `∂²J/∂y²` of Borell's function at `(x, y)`, with
`a = Φ⁻¹(x)`, `b = Φ⁻¹(y)`: `φ((a - ρ b) / √(1 - ρ²)) · (-ρ / φ(b)) / √(1 - ρ²)`. -/
def borellJComparisonJyyExplicit (ρ x y : ℝ) : ℝ :=
  gaussianPDF01
      ((stdNormalQuantile x - ρ * stdNormalQuantile y) /
        Real.sqrt (1 - ρ ^ (2 : ℕ))) *
    (-(ρ * (gaussianPDF01 (stdNormalQuantile y))⁻¹) /
      Real.sqrt (1 - ρ ^ (2 : ℕ)))

/-- The explicit formula for `∂²J_{ρ,δ}/∂x²`: `(1 - 2δ)²` times `borellJComparisonJxxExplicit`
at the regularized coordinates `δ + (1 - 2δ) x`, `δ + (1 - 2δ) y`. -/
def borellJRegularizedJxxExplicit (ρ δ x y : ℝ) : ℝ :=
  borellJRegularizedSlope δ ^ (2 : ℕ) *
    borellJComparisonJxxExplicit ρ
      (borellJRegularizedCoord δ x) (borellJRegularizedCoord δ y)

/-- The explicit formula for `∂²J_{ρ,δ}/∂y²`: `(1 - 2δ)²` times `borellJComparisonJyyExplicit`
at the regularized coordinates. -/
def borellJRegularizedJyyExplicit (ρ δ x y : ℝ) : ℝ :=
  borellJRegularizedSlope δ ^ (2 : ℕ) *
    borellJComparisonJyyExplicit ρ
      (borellJRegularizedCoord δ x) (borellJRegularizedCoord δ y)

theorem borellJRegularized_oneCoordJxx_eq_explicit
    {ρ δ x y : ℝ}
    (hρ : |ρ| < 1)
    (hcx :
      0 < borellJRegularizedCoord δ x ∧
        borellJRegularizedCoord δ x < 1)
    (hcy :
      0 < borellJRegularizedCoord δ y ∧
        borellJRegularizedCoord δ y < 1) :
    oneCoordJxx (fun u v : ℝ => borellJRegularized ρ δ u v) x y =
      borellJRegularizedJxxExplicit ρ δ x y := by
  rw [borellJRegularized_oneCoordJxx_eq_scale hρ hcx hcy,
    borellJComparison_oneCoordJxx_formula hρ hcx hcy]
  rfl

theorem borellJRegularized_oneCoordJyy_eq_explicit
    {ρ δ x y : ℝ}
    (hρ : |ρ| < 1)
    (hcx :
      0 < borellJRegularizedCoord δ x ∧
        borellJRegularizedCoord δ x < 1)
    (hcy :
      0 < borellJRegularizedCoord δ y ∧
        borellJRegularizedCoord δ y < 1) :
    oneCoordJyy (fun u v : ℝ => borellJRegularized ρ δ u v) x y =
      borellJRegularizedJyyExplicit ρ δ x y := by
  rw [borellJRegularized_oneCoordJyy_eq_scale hρ hcx hcy,
    borellJComparison_oneCoordJyy_formula hρ hcx hcy]
  rfl

theorem continuousAt_stdNormalQuantile_borellJRegularizedCoord
    {δ x : ℝ}
    (hcx :
      0 < borellJRegularizedCoord δ x ∧
        borellJRegularizedCoord δ x < 1) :
    ContinuousAt
      (fun z : ℝ => stdNormalQuantile (borellJRegularizedCoord δ z)) x := by
  have hcoord :
      ContinuousAt (fun z : ℝ => borellJRegularizedCoord δ z) x := by
    unfold borellJRegularizedCoord
    fun_prop
  exact (stdNormalQuantile_continuousAt hcx.1 hcx.2).comp hcoord

theorem continuousAt_borellJRegularizedJxxExplicit
    {ρ δ x y : ℝ}
    (hcx :
      0 < borellJRegularizedCoord δ x ∧
        borellJRegularizedCoord δ x < 1) :
    ContinuousAt (fun z : ℝ => borellJRegularizedJxxExplicit ρ δ z y) x := by
  let σ : ℝ := Real.sqrt (1 - ρ ^ (2 : ℕ))
  let qx : ℝ → ℝ :=
    fun z : ℝ => stdNormalQuantile (borellJRegularizedCoord δ z)
  let qy : ℝ := stdNormalQuantile (borellJRegularizedCoord δ y)
  have hqx : ContinuousAt qx x := by
    simpa [qx] using
      continuousAt_stdNormalQuantile_borellJRegularizedCoord
        (δ := δ) (x := x) hcx
  have hpdfqx : ContinuousAt (fun z : ℝ => gaussianPDF01 (qx z)) x :=
    gaussianPDF01_continuous.continuousAt.comp hqx
  have hinv_at : ContinuousAt Inv.inv (gaussianPDF01 (qx x)) :=
    (NormedField.continuousAt_inv
      (x := gaussianPDF01 (qx x))).2 (gaussianPDF01_ne_zero (qx x))
  have hinv :
      ContinuousAt (fun z : ℝ => (gaussianPDF01 (qx z))⁻¹) x :=
    ContinuousAt.comp hinv_at hpdfqx
  have harg :
      ContinuousAt (fun z : ℝ => (qy - ρ * qx z) / σ) x := by
    exact (continuousAt_const.sub (hqx.const_mul ρ)).div_const σ
  have hfactor :
      ContinuousAt (fun z : ℝ => -(ρ * (gaussianPDF01 (qx z))⁻¹) / σ) x := by
    exact ((hinv.const_mul ρ).neg).div_const σ
  have hmain :
      ContinuousAt
        (fun z : ℝ =>
          gaussianPDF01 ((qy - ρ * qx z) / σ) *
            (-(ρ * (gaussianPDF01 (qx z))⁻¹) / σ)) x :=
    (gaussianPDF01_continuous.continuousAt.comp harg).mul hfactor
  have hscale :
      ContinuousAt
        (fun _z : ℝ => borellJRegularizedSlope δ ^ (2 : ℕ)) x :=
    continuousAt_const
  change ContinuousAt
    ((fun _z : ℝ => borellJRegularizedSlope δ ^ (2 : ℕ)) *
      fun z : ℝ =>
        gaussianPDF01 ((qy - ρ * qx z) / σ) *
          (-(ρ * (gaussianPDF01 (qx z))⁻¹) / σ)) x
  exact hscale.mul hmain

theorem continuousAt_borellJRegularizedJyyExplicit
    {ρ δ x y : ℝ}
    (hcy :
      0 < borellJRegularizedCoord δ y ∧
        borellJRegularizedCoord δ y < 1) :
    ContinuousAt (fun z : ℝ => borellJRegularizedJyyExplicit ρ δ x z) y := by
  let σ : ℝ := Real.sqrt (1 - ρ ^ (2 : ℕ))
  let qx : ℝ := stdNormalQuantile (borellJRegularizedCoord δ x)
  let qy : ℝ → ℝ :=
    fun z : ℝ => stdNormalQuantile (borellJRegularizedCoord δ z)
  have hqy : ContinuousAt qy y := by
    simpa [qy] using
      continuousAt_stdNormalQuantile_borellJRegularizedCoord
        (δ := δ) (x := y) hcy
  have hpdfqy : ContinuousAt (fun z : ℝ => gaussianPDF01 (qy z)) y :=
    gaussianPDF01_continuous.continuousAt.comp hqy
  have hinv_at : ContinuousAt Inv.inv (gaussianPDF01 (qy y)) :=
    (NormedField.continuousAt_inv
      (x := gaussianPDF01 (qy y))).2 (gaussianPDF01_ne_zero (qy y))
  have hinv :
      ContinuousAt (fun z : ℝ => (gaussianPDF01 (qy z))⁻¹) y :=
    ContinuousAt.comp hinv_at hpdfqy
  have harg :
      ContinuousAt (fun z : ℝ => (qx - ρ * qy z) / σ) y := by
    exact (continuousAt_const.sub (hqy.const_mul ρ)).div_const σ
  have hfactor :
      ContinuousAt (fun z : ℝ => -(ρ * (gaussianPDF01 (qy z))⁻¹) / σ) y := by
    exact ((hinv.const_mul ρ).neg).div_const σ
  have hmain :
      ContinuousAt
        (fun z : ℝ =>
          gaussianPDF01 ((qx - ρ * qy z) / σ) *
            (-(ρ * (gaussianPDF01 (qy z))⁻¹) / σ)) y :=
    (gaussianPDF01_continuous.continuousAt.comp harg).mul hfactor
  have hscale :
      ContinuousAt
        (fun _z : ℝ => borellJRegularizedSlope δ ^ (2 : ℕ)) y :=
    continuousAt_const
  change ContinuousAt
    ((fun _z : ℝ => borellJRegularizedSlope δ ^ (2 : ℕ)) *
      fun z : ℝ =>
        gaussianPDF01 ((qx - ρ * qy z) / σ) *
          (-(ρ * (gaussianPDF01 (qy z))⁻¹) / σ)) y
  exact hscale.mul hmain

theorem continuousAt_borellJRegularized_oneCoordJxx
    {ρ δ x y : ℝ}
    (hρ : |ρ| < 1)
    (hcx :
      0 < borellJRegularizedCoord δ x ∧
        borellJRegularizedCoord δ x < 1)
    (hcy :
      0 < borellJRegularizedCoord δ y ∧
        borellJRegularizedCoord δ y < 1) :
    ContinuousAt
      (fun z : ℝ =>
        oneCoordJxx (fun u v : ℝ => borellJRegularized ρ δ u v) z y) x := by
  have hcont := continuousAt_borellJRegularizedJxxExplicit
    (ρ := ρ) (δ := δ) (x := x) (y := y) hcx
  have hnear := eventually_borellJRegularizedCoord_interior hcx
  have heq :
      (fun z : ℝ =>
        oneCoordJxx (fun u v : ℝ => borellJRegularized ρ δ u v) z y) =ᶠ[nhds x]
        (fun z : ℝ => borellJRegularizedJxxExplicit ρ δ z y) := by
    filter_upwards [hnear] with z hz
    exact borellJRegularized_oneCoordJxx_eq_explicit
      (ρ := ρ) (δ := δ) (x := z) (y := y) hρ hz hcy
  exact hcont.congr_of_eventuallyEq heq

theorem continuousAt_borellJRegularized_oneCoordJyy
    {ρ δ x y : ℝ}
    (hρ : |ρ| < 1)
    (hcx :
      0 < borellJRegularizedCoord δ x ∧
        borellJRegularizedCoord δ x < 1)
    (hcy :
      0 < borellJRegularizedCoord δ y ∧
        borellJRegularizedCoord δ y < 1) :
    ContinuousAt
      (fun z : ℝ =>
        oneCoordJyy (fun u v : ℝ => borellJRegularized ρ δ u v) x z) y := by
  have hcont := continuousAt_borellJRegularizedJyyExplicit
    (ρ := ρ) (δ := δ) (x := x) (y := y) hcy
  have hnear := eventually_borellJRegularizedCoord_interior hcy
  have heq :
      (fun z : ℝ =>
        oneCoordJyy (fun u v : ℝ => borellJRegularized ρ δ u v) x z) =ᶠ[nhds y]
        (fun z : ℝ => borellJRegularizedJyyExplicit ρ δ x z) := by
    filter_upwards [hnear] with z hz
    exact borellJRegularized_oneCoordJyy_eq_explicit
      (ρ := ρ) (δ := δ) (x := x) (y := z) hρ hcx hz
  exact hcont.congr_of_eventuallyEq heq

theorem continuousOn_borellJRegularized_oneCoordJxx
    {ρ δ y : ℝ}
    (hρ : |ρ| < 1)
    (hδ_pos : 0 < δ)
    (hδ_lt : δ < 1 / 2)
    (hy : 0 ≤ y ∧ y ≤ 1) :
    ContinuousOn
      (fun z : ℝ =>
        oneCoordJxx (fun u v : ℝ => borellJRegularized ρ δ u v) z y)
      (Set.Icc 0 1) := by
  intro z hz
  exact (continuousAt_borellJRegularized_oneCoordJxx
    (ρ := ρ) (δ := δ) (x := z) (y := y) hρ
    (borellJRegularizedCoord_interior ⟨hz.1, hz.2⟩ hδ_pos hδ_lt)
    (borellJRegularizedCoord_interior hy hδ_pos hδ_lt)).continuousWithinAt

theorem continuousOn_borellJRegularized_oneCoordJyy
    {ρ δ x : ℝ}
    (hρ : |ρ| < 1)
    (hδ_pos : 0 < δ)
    (hδ_lt : δ < 1 / 2)
    (hx : 0 ≤ x ∧ x ≤ 1) :
    ContinuousOn
      (fun z : ℝ =>
        oneCoordJyy (fun u v : ℝ => borellJRegularized ρ δ u v) x z)
      (Set.Icc 0 1) := by
  intro z hz
  exact (continuousAt_borellJRegularized_oneCoordJyy
    (ρ := ρ) (δ := δ) (x := x) (y := z) hρ
    (borellJRegularizedCoord_interior hx hδ_pos hδ_lt)
    (borellJRegularizedCoord_interior ⟨hz.1, hz.2⟩ hδ_pos hδ_lt)).continuousWithinAt

/-- The explicit regularized `Jxx` formula is continuous in both variables at interior points. -/
theorem continuousAt_borellJRegularizedJxxExplicit_prod
    {ρ δ : ℝ} {p : ℝ × ℝ}
    (hcx :
      0 < borellJRegularizedCoord δ p.1 ∧
        borellJRegularizedCoord δ p.1 < 1)
    (hcy :
      0 < borellJRegularizedCoord δ p.2 ∧
        borellJRegularizedCoord δ p.2 < 1) :
    ContinuousAt
      (fun q : ℝ × ℝ => borellJRegularizedJxxExplicit ρ δ q.1 q.2) p := by
  let σ : ℝ := Real.sqrt (1 - ρ ^ (2 : ℕ))
  let qx : ℝ × ℝ → ℝ :=
    fun q : ℝ × ℝ => stdNormalQuantile (borellJRegularizedCoord δ q.1)
  let qy : ℝ × ℝ → ℝ :=
    fun q : ℝ × ℝ => stdNormalQuantile (borellJRegularizedCoord δ q.2)
  have hqx : ContinuousAt qx p := by
    have hbase :=
      continuousAt_stdNormalQuantile_borellJRegularizedCoord
        (δ := δ) (x := p.1) hcx
    change ContinuousAt
      ((fun z : ℝ => stdNormalQuantile (borellJRegularizedCoord δ z)) ∘ Prod.fst) p
    exact hbase.comp continuousAt_fst
  have hqy : ContinuousAt qy p := by
    have hbase :=
      continuousAt_stdNormalQuantile_borellJRegularizedCoord
        (δ := δ) (x := p.2) hcy
    change ContinuousAt
      ((fun z : ℝ => stdNormalQuantile (borellJRegularizedCoord δ z)) ∘ Prod.snd) p
    exact hbase.comp continuousAt_snd
  have hpdfqx : ContinuousAt (fun q : ℝ × ℝ => gaussianPDF01 (qx q)) p :=
    gaussianPDF01_continuous.continuousAt.comp hqx
  have hinv_at : ContinuousAt Inv.inv (gaussianPDF01 (qx p)) :=
    (NormedField.continuousAt_inv
      (x := gaussianPDF01 (qx p))).2 (gaussianPDF01_ne_zero (qx p))
  have hinv :
      ContinuousAt (fun q : ℝ × ℝ => (gaussianPDF01 (qx q))⁻¹) p :=
    ContinuousAt.comp hinv_at hpdfqx
  have harg :
      ContinuousAt (fun q : ℝ × ℝ => (qy q - ρ * qx q) / σ) p := by
    exact (hqy.sub (hqx.const_mul ρ)).div_const σ
  have hfactor :
      ContinuousAt (fun q : ℝ × ℝ => -(ρ * (gaussianPDF01 (qx q))⁻¹) / σ) p := by
    exact ((hinv.const_mul ρ).neg).div_const σ
  have hmain :
      ContinuousAt
        (fun q : ℝ × ℝ =>
          gaussianPDF01 ((qy q - ρ * qx q) / σ) *
            (-(ρ * (gaussianPDF01 (qx q))⁻¹) / σ)) p :=
    (gaussianPDF01_continuous.continuousAt.comp harg).mul hfactor
  have hscale :
      ContinuousAt
        (fun _q : ℝ × ℝ => borellJRegularizedSlope δ ^ (2 : ℕ)) p :=
    continuousAt_const
  change ContinuousAt
    ((fun _q : ℝ × ℝ => borellJRegularizedSlope δ ^ (2 : ℕ)) *
      fun q : ℝ × ℝ =>
        gaussianPDF01 ((qy q - ρ * qx q) / σ) *
          (-(ρ * (gaussianPDF01 (qx q))⁻¹) / σ)) p
  exact hscale.mul hmain

/-- The explicit regularized `Jyy` formula is continuous in both variables at interior points. -/
theorem continuousAt_borellJRegularizedJyyExplicit_prod
    {ρ δ : ℝ} {p : ℝ × ℝ}
    (hcx :
      0 < borellJRegularizedCoord δ p.1 ∧
        borellJRegularizedCoord δ p.1 < 1)
    (hcy :
      0 < borellJRegularizedCoord δ p.2 ∧
        borellJRegularizedCoord δ p.2 < 1) :
    ContinuousAt
      (fun q : ℝ × ℝ => borellJRegularizedJyyExplicit ρ δ q.1 q.2) p := by
  let σ : ℝ := Real.sqrt (1 - ρ ^ (2 : ℕ))
  let qx : ℝ × ℝ → ℝ :=
    fun q : ℝ × ℝ => stdNormalQuantile (borellJRegularizedCoord δ q.1)
  let qy : ℝ × ℝ → ℝ :=
    fun q : ℝ × ℝ => stdNormalQuantile (borellJRegularizedCoord δ q.2)
  have hqx : ContinuousAt qx p := by
    have hbase :=
      continuousAt_stdNormalQuantile_borellJRegularizedCoord
        (δ := δ) (x := p.1) hcx
    change ContinuousAt
      ((fun z : ℝ => stdNormalQuantile (borellJRegularizedCoord δ z)) ∘ Prod.fst) p
    exact hbase.comp continuousAt_fst
  have hqy : ContinuousAt qy p := by
    have hbase :=
      continuousAt_stdNormalQuantile_borellJRegularizedCoord
        (δ := δ) (x := p.2) hcy
    change ContinuousAt
      ((fun z : ℝ => stdNormalQuantile (borellJRegularizedCoord δ z)) ∘ Prod.snd) p
    exact hbase.comp continuousAt_snd
  have hpdfqy : ContinuousAt (fun q : ℝ × ℝ => gaussianPDF01 (qy q)) p :=
    gaussianPDF01_continuous.continuousAt.comp hqy
  have hinv_at : ContinuousAt Inv.inv (gaussianPDF01 (qy p)) :=
    (NormedField.continuousAt_inv
      (x := gaussianPDF01 (qy p))).2 (gaussianPDF01_ne_zero (qy p))
  have hinv :
      ContinuousAt (fun q : ℝ × ℝ => (gaussianPDF01 (qy q))⁻¹) p :=
    ContinuousAt.comp hinv_at hpdfqy
  have harg :
      ContinuousAt (fun q : ℝ × ℝ => (qx q - ρ * qy q) / σ) p := by
    exact (hqx.sub (hqy.const_mul ρ)).div_const σ
  have hfactor :
      ContinuousAt (fun q : ℝ × ℝ => -(ρ * (gaussianPDF01 (qy q))⁻¹) / σ) p := by
    exact ((hinv.const_mul ρ).neg).div_const σ
  have hmain :
      ContinuousAt
        (fun q : ℝ × ℝ =>
          gaussianPDF01 ((qx q - ρ * qy q) / σ) *
            (-(ρ * (gaussianPDF01 (qy q))⁻¹) / σ)) p :=
    (gaussianPDF01_continuous.continuousAt.comp harg).mul hfactor
  have hscale :
      ContinuousAt
        (fun _q : ℝ × ℝ => borellJRegularizedSlope δ ^ (2 : ℕ)) p :=
    continuousAt_const
  change ContinuousAt
    ((fun _q : ℝ × ℝ => borellJRegularizedSlope δ ^ (2 : ℕ)) *
      fun q : ℝ × ℝ =>
        gaussianPDF01 ((qx q - ρ * qy q) / σ) *
          (-(ρ * (gaussianPDF01 (qy q))⁻¹) / σ)) p
  exact hscale.mul hmain

/-- `∂²J_{ρ,δ}/∂x²` is jointly continuous at points where both regularized coordinates lie in
`(0, 1)`. -/
theorem continuousAt_borellJRegularized_oneCoordJxx_prod
    {ρ δ : ℝ} {p : ℝ × ℝ}
    (hρ : |ρ| < 1)
    (hcx :
      0 < borellJRegularizedCoord δ p.1 ∧
        borellJRegularizedCoord δ p.1 < 1)
    (hcy :
      0 < borellJRegularizedCoord δ p.2 ∧
        borellJRegularizedCoord δ p.2 < 1) :
    ContinuousAt
      (fun q : ℝ × ℝ =>
        oneCoordJxx (fun u v : ℝ => borellJRegularized ρ δ u v) q.1 q.2) p := by
  have hcont :=
    continuousAt_borellJRegularizedJxxExplicit_prod
      (ρ := ρ) (δ := δ) (p := p) hcx hcy
  have hnearx_pair :
      ∀ᶠ q : ℝ × ℝ in nhds p,
        0 < borellJRegularizedCoord δ q.1 ∧
          borellJRegularizedCoord δ q.1 < 1 :=
    continuousAt_fst.eventually (eventually_borellJRegularizedCoord_interior hcx)
  have hneary_pair :
      ∀ᶠ q : ℝ × ℝ in nhds p,
        0 < borellJRegularizedCoord δ q.2 ∧
          borellJRegularizedCoord δ q.2 < 1 :=
    continuousAt_snd.eventually (eventually_borellJRegularizedCoord_interior hcy)
  have heq :
      (fun q : ℝ × ℝ =>
        oneCoordJxx (fun u v : ℝ => borellJRegularized ρ δ u v) q.1 q.2) =ᶠ[nhds p]
        (fun q : ℝ × ℝ => borellJRegularizedJxxExplicit ρ δ q.1 q.2) := by
    filter_upwards [hnearx_pair, hneary_pair] with q hqx hqy
    exact borellJRegularized_oneCoordJxx_eq_explicit
      (ρ := ρ) (δ := δ) (x := q.1) (y := q.2) hρ hqx hqy
  exact hcont.congr_of_eventuallyEq heq

/-- `∂²J_{ρ,δ}/∂y²` is jointly continuous at points where both regularized coordinates lie in
`(0, 1)`. -/
theorem continuousAt_borellJRegularized_oneCoordJyy_prod
    {ρ δ : ℝ} {p : ℝ × ℝ}
    (hρ : |ρ| < 1)
    (hcx :
      0 < borellJRegularizedCoord δ p.1 ∧
        borellJRegularizedCoord δ p.1 < 1)
    (hcy :
      0 < borellJRegularizedCoord δ p.2 ∧
        borellJRegularizedCoord δ p.2 < 1) :
    ContinuousAt
      (fun q : ℝ × ℝ =>
        oneCoordJyy (fun u v : ℝ => borellJRegularized ρ δ u v) q.1 q.2) p := by
  have hcont :=
    continuousAt_borellJRegularizedJyyExplicit_prod
      (ρ := ρ) (δ := δ) (p := p) hcx hcy
  have hnearx_pair :
      ∀ᶠ q : ℝ × ℝ in nhds p,
        0 < borellJRegularizedCoord δ q.1 ∧
          borellJRegularizedCoord δ q.1 < 1 :=
    continuousAt_fst.eventually (eventually_borellJRegularizedCoord_interior hcx)
  have hneary_pair :
      ∀ᶠ q : ℝ × ℝ in nhds p,
        0 < borellJRegularizedCoord δ q.2 ∧
          borellJRegularizedCoord δ q.2 < 1 :=
    continuousAt_snd.eventually (eventually_borellJRegularizedCoord_interior hcy)
  have heq :
      (fun q : ℝ × ℝ =>
        oneCoordJyy (fun u v : ℝ => borellJRegularized ρ δ u v) q.1 q.2) =ᶠ[nhds p]
        (fun q : ℝ × ℝ => borellJRegularizedJyyExplicit ρ δ q.1 q.2) := by
    filter_upwards [hnearx_pair, hneary_pair] with q hqx hqy
    exact borellJRegularized_oneCoordJyy_eq_explicit
      (ρ := ρ) (δ := δ) (x := q.1) (y := q.2) hρ hqx hqy
  exact hcont.congr_of_eventuallyEq heq

theorem continuousOn_borellJRegularized_oneCoordJxx_prod
    {ρ δ : ℝ}
    (hρ : |ρ| < 1)
    (hδ_pos : 0 < δ)
    (hδ_lt : δ < 1 / 2) :
    ContinuousOn
      (fun q : ℝ × ℝ =>
        oneCoordJxx (fun u v : ℝ => borellJRegularized ρ δ u v) q.1 q.2)
      (Set.Icc 0 1 ×ˢ Set.Icc 0 1) := by
  intro p hp
  exact (continuousAt_borellJRegularized_oneCoordJxx_prod
    (ρ := ρ) (δ := δ) (p := p) hρ
    (borellJRegularizedCoord_interior ⟨hp.1.1, hp.1.2⟩ hδ_pos hδ_lt)
    (borellJRegularizedCoord_interior ⟨hp.2.1, hp.2.2⟩ hδ_pos hδ_lt)).continuousWithinAt

theorem continuousOn_borellJRegularized_oneCoordJyy_prod
    {ρ δ : ℝ}
    (hρ : |ρ| < 1)
    (hδ_pos : 0 < δ)
    (hδ_lt : δ < 1 / 2) :
    ContinuousOn
      (fun q : ℝ × ℝ =>
        oneCoordJyy (fun u v : ℝ => borellJRegularized ρ δ u v) q.1 q.2)
      (Set.Icc 0 1 ×ˢ Set.Icc 0 1) := by
  intro p hp
  exact (continuousAt_borellJRegularized_oneCoordJyy_prod
    (ρ := ρ) (δ := δ) (p := p) hρ
    (borellJRegularizedCoord_interior ⟨hp.1.1, hp.1.2⟩ hδ_pos hδ_lt)
    (borellJRegularizedCoord_interior ⟨hp.2.1, hp.2.2⟩ hδ_pos hδ_lt)).continuousWithinAt

/-- The mixed derivative `borellJRegularizedMixedXY` is jointly continuous at points where both
regularized coordinates lie in `(0, 1)`. -/
theorem continuousAt_borellJRegularizedMixedXY_prod
    {ρ δ : ℝ} {p : ℝ × ℝ}
    (hcx :
      0 < borellJRegularizedCoord δ p.1 ∧
        borellJRegularizedCoord δ p.1 < 1)
    (hcy :
      0 < borellJRegularizedCoord δ p.2 ∧
        borellJRegularizedCoord δ p.2 < 1) :
    ContinuousAt
      (fun q : ℝ × ℝ => borellJRegularizedMixedXY ρ δ q.1 q.2) p := by
  let σ : ℝ := Real.sqrt (1 - ρ ^ (2 : ℕ))
  let qx : ℝ × ℝ → ℝ :=
    fun q : ℝ × ℝ => stdNormalQuantile (borellJRegularizedCoord δ q.1)
  let qy : ℝ × ℝ → ℝ :=
    fun q : ℝ × ℝ => stdNormalQuantile (borellJRegularizedCoord δ q.2)
  have hqx : ContinuousAt qx p := by
    have hbase :=
      continuousAt_stdNormalQuantile_borellJRegularizedCoord
        (δ := δ) (x := p.1) hcx
    change ContinuousAt
      ((fun z : ℝ => stdNormalQuantile (borellJRegularizedCoord δ z)) ∘ Prod.fst) p
    exact hbase.comp continuousAt_fst
  have hqy : ContinuousAt qy p := by
    have hbase :=
      continuousAt_stdNormalQuantile_borellJRegularizedCoord
        (δ := δ) (x := p.2) hcy
    change ContinuousAt
      ((fun z : ℝ => stdNormalQuantile (borellJRegularizedCoord δ z)) ∘ Prod.snd) p
    exact hbase.comp continuousAt_snd
  have hpdfqy : ContinuousAt (fun q : ℝ × ℝ => gaussianPDF01 (qy q)) p :=
    gaussianPDF01_continuous.continuousAt.comp hqy
  have hinv_at : ContinuousAt Inv.inv (gaussianPDF01 (qy p)) :=
    (NormedField.continuousAt_inv
      (x := gaussianPDF01 (qy p))).2 (gaussianPDF01_ne_zero (qy p))
  have hinv :
      ContinuousAt (fun q : ℝ × ℝ => (gaussianPDF01 (qy q))⁻¹) p :=
    ContinuousAt.comp hinv_at hpdfqy
  have harg :
      ContinuousAt (fun q : ℝ × ℝ => (qy q - ρ * qx q) / σ) p := by
    exact (hqy.sub (hqx.const_mul ρ)).div_const σ
  have hfactor :
      ContinuousAt (fun q : ℝ × ℝ => (gaussianPDF01 (qy q))⁻¹ / σ) p := by
    exact hinv.div_const σ
  have hmain :
      ContinuousAt
        (fun q : ℝ × ℝ =>
          gaussianPDF01 ((qy q - ρ * qx q) / σ) *
            ((gaussianPDF01 (qy q))⁻¹ / σ)) p :=
    (gaussianPDF01_continuous.continuousAt.comp harg).mul hfactor
  have hscale :
      ContinuousAt
        (fun _q : ℝ × ℝ => borellJRegularizedSlope δ ^ (2 : ℕ)) p :=
    continuousAt_const
  change ContinuousAt
    ((fun _q : ℝ × ℝ => borellJRegularizedSlope δ ^ (2 : ℕ)) *
      fun q : ℝ × ℝ =>
        gaussianPDF01 ((qy q - ρ * qx q) / σ) *
          ((gaussianPDF01 (qy q))⁻¹ / σ)) p
  exact hscale.mul hmain

theorem continuousOn_borellJRegularizedMixedXY_prod
    {ρ δ : ℝ}
    (hδ_pos : 0 < δ)
    (hδ_lt : δ < 1 / 2) :
    ContinuousOn
      (fun q : ℝ × ℝ => borellJRegularizedMixedXY ρ δ q.1 q.2)
      (Set.Icc 0 1 ×ˢ Set.Icc 0 1) := by
  intro p hp
  exact (continuousAt_borellJRegularizedMixedXY_prod
    (ρ := ρ) (δ := δ) (p := p)
    (borellJRegularizedCoord_interior ⟨hp.1.1, hp.1.2⟩ hδ_pos hδ_lt)
    (borellJRegularizedCoord_interior ⟨hp.2.1, hp.2.2⟩ hδ_pos hδ_lt)).continuousWithinAt

/--
For `0 < δ < 1/2`, the mixed derivative `borellJRegularizedMixedXY ρ δ` is bounded above on
`[0,1]²` by a positive constant.
-/
theorem exists_borellJRegularizedMixedXY_upperBound
    {ρ δ : ℝ}
    (hδ_pos : 0 < δ)
    (hδ_lt : δ < 1 / 2) :
    ∃ C : ℝ, 0 < C ∧
      ∀ x y : ℝ, x ∈ Set.Icc 0 1 → y ∈ Set.Icc 0 1 →
        borellJRegularizedMixedXY ρ δ x y ≤ C := by
  let square : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
  have hsquare_compact : IsCompact square :=
    isCompact_Icc.prod isCompact_Icc
  have hsquare_nonempty : square.Nonempty := by
    refine ⟨(0, 0), ?_⟩
    simp [square]
  have hcont :
      ContinuousOn
        (fun q : ℝ × ℝ => borellJRegularizedMixedXY ρ δ q.1 q.2)
        square := by
    simpa [square] using
      continuousOn_borellJRegularizedMixedXY_prod
        (ρ := ρ) (δ := δ) hδ_pos hδ_lt
  rcases hsquare_compact.exists_isMaxOn hsquare_nonempty hcont with
    ⟨p, hp, hpmax⟩
  refine ⟨max (borellJRegularizedMixedXY ρ δ p.1 p.2) 1,
    lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  have hmax_forall :
      ∀ q : ℝ × ℝ, q ∈ square →
        borellJRegularizedMixedXY ρ δ q.1 q.2 ≤
          borellJRegularizedMixedXY ρ δ p.1 p.2 := by
    simpa [IsMaxOn, IsMaxFilter] using hpmax
  intro x y hx hy
  have hle :=
    hmax_forall (x, y) (by
      simp [square, hx.1, hx.2, hy.1, hy.2])
  exact hle.trans (le_max_left _ _)

theorem exists_uniform_negative_upper_on_compact
    {α : Type*} [TopologicalSpace α] {s : Set α} {φ : α → ℝ}
    (hcompact : IsCompact s)
    (hcont : ContinuousOn φ s)
    (hneg : ∀ z : α, z ∈ s → φ z < 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ z : α, z ∈ s → φ z ≤ -c := by
  have hnegCont : ContinuousOn (fun z : α => -φ z) s :=
    hcont.neg
  have hpos : ∀ z : α, z ∈ s → 0 < -φ z := by
    intro z hz
    exact neg_pos.mpr (hneg z hz)
  rcases hcompact.exists_forall_le' hnegCont hpos with
    ⟨c, hc_pos, hc_le⟩
  refine ⟨c, hc_pos, ?_⟩
  intro z hz
  have := hc_le z hz
  linarith

/--
For `0 < ρ < 1` and `0 < δ < 1/2` there is `c > 0` with `∂²J_{ρ,δ}/∂x² ≤ -c` on all of
`[0,1]²`.
-/
theorem exists_borellJRegularized_globalXStrongConcavityConstant
    {ρ δ : ℝ}
    (hρ_abs : |ρ| < 1)
    (hρ_pos : 0 < ρ)
    (hδ_pos : 0 < δ)
    (hδ_lt : δ < 1 / 2) :
    ∃ c : ℝ, 0 < c ∧
      ∀ x y : ℝ, x ∈ Set.Icc 0 1 → y ∈ Set.Icc 0 1 →
        oneCoordJxx (fun u v : ℝ => borellJRegularized ρ δ u v) x y ≤ -c := by
  rcases exists_uniform_negative_upper_on_compact
    (s := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)
    (φ := fun q : ℝ × ℝ =>
      oneCoordJxx (fun u v : ℝ => borellJRegularized ρ δ u v) q.1 q.2)
    (isCompact_Icc.prod isCompact_Icc)
    (continuousOn_borellJRegularized_oneCoordJxx_prod hρ_abs hδ_pos hδ_lt)
    (fun q hq =>
      borellJRegularized_oneCoordJxx_neg
        hρ_abs hρ_pos hδ_pos hδ_lt
        ⟨hq.1.1, hq.1.2⟩ ⟨hq.2.1, hq.2.2⟩) with
    ⟨c, hc_pos, hc_bound⟩
  refine ⟨c, hc_pos, ?_⟩
  intro x y hx hy
  exact hc_bound (x, y) ⟨hx, hy⟩

/--
For `0 < ρ < 1` and `0 < δ < 1/2` there is `c > 0` with `∂²J_{ρ,δ}/∂y² ≤ -c` on all of
`[0,1]²`.
-/
theorem exists_borellJRegularized_globalYStrongConcavityConstant
    {ρ δ : ℝ}
    (hρ_abs : |ρ| < 1)
    (hρ_pos : 0 < ρ)
    (hδ_pos : 0 < δ)
    (hδ_lt : δ < 1 / 2) :
    ∃ c : ℝ, 0 < c ∧
      ∀ x y : ℝ, x ∈ Set.Icc 0 1 → y ∈ Set.Icc 0 1 →
        oneCoordJyy (fun u v : ℝ => borellJRegularized ρ δ u v) x y ≤ -c := by
  rcases exists_uniform_negative_upper_on_compact
    (s := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)
    (φ := fun q : ℝ × ℝ =>
      oneCoordJyy (fun u v : ℝ => borellJRegularized ρ δ u v) q.1 q.2)
    (isCompact_Icc.prod isCompact_Icc)
    (continuousOn_borellJRegularized_oneCoordJyy_prod hρ_abs hδ_pos hδ_lt)
    (fun q hq =>
      borellJRegularized_oneCoordJyy_neg
        hρ_abs hρ_pos hδ_pos hδ_lt
        ⟨hq.1.1, hq.1.2⟩ ⟨hq.2.1, hq.2.2⟩) with
    ⟨c, hc_pos, hc_bound⟩
  refine ⟨c, hc_pos, ?_⟩
  intro x y hx hy
  exact hc_bound (x, y) ⟨hx, hy⟩

/--
Uniform strong concavity of `J_{ρ,δ}` in each coordinate: for `0 < ρ < 1` and `0 < δ < 1/2`
a single `c > 0` satisfies `∂²J_{ρ,δ}/∂x² ≤ -c` and `∂²J_{ρ,δ}/∂y² ≤ -c` on `[0,1]²`.
-/
theorem exists_borellJRegularized_globalStrongConcavityConstant
    {ρ δ : ℝ}
    (hρ_abs : |ρ| < 1)
    (hρ_pos : 0 < ρ)
    (hδ_pos : 0 < δ)
    (hδ_lt : δ < 1 / 2) :
    ∃ c : ℝ, 0 < c ∧
      (∀ x y : ℝ, x ∈ Set.Icc 0 1 → y ∈ Set.Icc 0 1 →
        oneCoordJxx (fun u v : ℝ => borellJRegularized ρ δ u v) x y ≤ -c) ∧
      (∀ x y : ℝ, x ∈ Set.Icc 0 1 → y ∈ Set.Icc 0 1 →
        oneCoordJyy (fun u v : ℝ => borellJRegularized ρ δ u v) x y ≤ -c) := by
  rcases exists_borellJRegularized_globalXStrongConcavityConstant
    hρ_abs hρ_pos hδ_pos hδ_lt with ⟨cx, hcx_pos, hcx⟩
  rcases exists_borellJRegularized_globalYStrongConcavityConstant
    hρ_abs hρ_pos hδ_pos hδ_lt with ⟨cy, hcy_pos, hcy⟩
  refine ⟨min cx cy, lt_min hcx_pos hcy_pos, ?_, ?_⟩
  · intro x y hx hy
    have hcx' := hcx x y hx hy
    have hmin : -(min cx cy) ≥ -cx := by
      linarith [min_le_left cx cy]
    linarith
  · intro x y hx hy
    have hcy' := hcy x y hx hy
    have hmin : -(min cx cy) ≥ -cy := by
      linarith [min_le_right cx cy]
    linarith

/--
For `0 < ρ < 1`, `0 < δ < 1/2` and `y ∈ [0,1]` there is `c > 0` with
`∂²J_{ρ,δ}/∂x² (z, y) ≤ -c` for all `z ∈ [0,1]`.
-/
theorem exists_borellJRegularized_xStrongConcavityConstant
    {ρ δ y : ℝ}
    (hρ_abs : |ρ| < 1)
    (hρ_pos : 0 < ρ)
    (hδ_pos : 0 < δ)
    (hδ_lt : δ < 1 / 2)
    (hy : 0 ≤ y ∧ y ≤ 1) :
    ∃ c : ℝ, 0 < c ∧
      ∀ z : ℝ, z ∈ Set.Icc 0 1 →
        oneCoordJxx (fun u v : ℝ => borellJRegularized ρ δ u v) z y ≤ -c :=
  exists_borellJRegularized_xStrongConcavityConstant_of_continuousOn
    hρ_abs hρ_pos hδ_pos hδ_lt hy
    (continuousOn_borellJRegularized_oneCoordJxx hρ_abs hδ_pos hδ_lt hy)

/--
For `0 < ρ < 1`, `0 < δ < 1/2` and `x ∈ [0,1]` there is `c > 0` with
`∂²J_{ρ,δ}/∂y² (x, z) ≤ -c` for all `z ∈ [0,1]`.
-/
theorem exists_borellJRegularized_yStrongConcavityConstant
    {ρ δ x : ℝ}
    (hρ_abs : |ρ| < 1)
    (hρ_pos : 0 < ρ)
    (hδ_pos : 0 < δ)
    (hδ_lt : δ < 1 / 2)
    (hx : 0 ≤ x ∧ x ≤ 1) :
    ∃ c : ℝ, 0 < c ∧
      ∀ z : ℝ, z ∈ Set.Icc 0 1 →
        oneCoordJyy (fun u v : ℝ => borellJRegularized ρ δ u v) x z ≤ -c :=
  exists_borellJRegularized_yStrongConcavityConstant_of_continuousOn
    hρ_abs hρ_pos hδ_pos hδ_lt hx
    (continuousOn_borellJRegularized_oneCoordJyy hρ_abs hδ_pos hδ_lt hx)

end

end
end UniqueGames
