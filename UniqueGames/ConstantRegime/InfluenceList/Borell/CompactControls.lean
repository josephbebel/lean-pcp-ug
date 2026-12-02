import UniqueGames.ConstantRegime.InfluenceList.Doob.AdaptiveScalars
import UniqueGames.InfluenceList.BorellHessian.CompactThirdPartials

/-!
# UniqueGames.ConstantRegime.InfluenceList.Borell.CompactControls

Paper-facing compact analytic constants for regularized Borell.

The derivative files prove separate compactness facts: bounded third partials,
bounded derivatives of the mixed Hessian entry, and a compact strong-concavity
constant.  The Doob tail-profile route needs those constants as one coherent
package before the final pointwise Taylor/mixed-difference calculus step.  This file
combines the existing compact facts without editing the lower-level analytic
files.
-/

namespace UniqueGames.ConstantRegime
open Gaussian

noncomputable section

theorem _root_.UniqueGames.BorellJRegularizedCompactThirdPartialControl.mono
    {ρ δ C D : ℝ}
    (hcontrol : BorellJRegularizedCompactThirdPartialControl ρ δ C)
    (hCD : C ≤ D) :
    BorellJRegularizedCompactThirdPartialControl ρ δ D where
  pos := lt_of_lt_of_le hcontrol.pos hCD
  xxx := by
    intro p hp
    exact (hcontrol.xxx p hp).trans hCD
  xxy := by
    intro p hp
    exact (hcontrol.xxy p hp).trans hCD
  xyy := by
    intro p hp
    exact (hcontrol.xyy p hp).trans hCD
  yyy := by
    intro p hp
    exact (hcontrol.yyy p hp).trans hCD

theorem _root_.UniqueGames.BorellJRegularizedCompactMixedPartialControl.mono
    {ρ δ C D : ℝ}
    (hcontrol : BorellJRegularizedCompactMixedPartialControl ρ δ C)
    (hCD : C ≤ D) :
    BorellJRegularizedCompactMixedPartialControl ρ δ D where
  pos := lt_of_lt_of_le hcontrol.pos hCD
  x_deriv := by
    intro p hp
    exact (hcontrol.x_deriv p hp).trans hCD
  y_deriv := by
    intro p hp
    exact (hcontrol.y_deriv p hp).trans hCD

/--
Compact regularized-Borell derivative and concavity constants, with a single
third-order scale `C₃`.

The `third` field controls the pure third-partial directions of `Jxx` and
`Jyy`; `mixed` controls derivatives of `Jxy`; the two strong-concavity fields
are the uniform diagonal Hessian upper bounds on `[0,1]^2`.
-/
structure RegularizedBorellCompactDerivativeControls
    (ρ δ C₃ c₀ : ℝ) : Prop where
  third : BorellJRegularizedCompactThirdPartialControl ρ δ C₃
  mixed : BorellJRegularizedCompactMixedPartialControl ρ δ C₃
  c0_pos : 0 < c₀
  strongX :
    ∀ x y : ℝ,
      x ∈ Set.Icc (0 : ℝ) 1 →
      y ∈ Set.Icc (0 : ℝ) 1 →
        oneCoordJxx (fun u v : ℝ => borellJRegularized ρ δ u v) x y ≤ -c₀
  strongY :
    ∀ x y : ℝ,
      x ∈ Set.Icc (0 : ℝ) 1 →
      y ∈ Set.Icc (0 : ℝ) 1 →
        oneCoordJyy (fun u v : ℝ => borellJRegularized ρ δ u v) x y ≤ -c₀

theorem RegularizedBorellCompactDerivativeControls.C3_pos
    {ρ δ C₃ c₀ : ℝ}
    (hcontrol : RegularizedBorellCompactDerivativeControls ρ δ C₃ c₀) :
    0 < C₃ :=
  hcontrol.third.pos

/--
The compact third-partial bounds make the first diagonal Hessian entry
Lipschitz on the whole regularized unit square.
-/
theorem RegularizedBorellCompactDerivativeControls.oneCoordJxx_lipschitz_unitSquare
    {ρ δ C₃ c₀ x₁ x₂ y₁ y₂ : ℝ}
    (hcontrol : RegularizedBorellCompactDerivativeControls ρ δ C₃ c₀)
    (hρ_abs : |ρ| < 1)
    (hδ_pos : 0 < δ)
    (hδ_lt : δ < 1 / 2)
    (hx₁ : x₁ ∈ Set.Icc (0 : ℝ) 1)
    (hx₂ : x₂ ∈ Set.Icc (0 : ℝ) 1)
    (hy₁ : y₁ ∈ Set.Icc (0 : ℝ) 1)
    (hy₂ : y₂ ∈ Set.Icc (0 : ℝ) 1) :
    |oneCoordJxx (fun u v : ℝ => borellJRegularized ρ δ u v) x₂ y₂ -
        oneCoordJxx (fun u v : ℝ => borellJRegularized ρ δ u v) x₁ y₁|
      ≤ C₃ * (|x₂ - x₁| + |y₂ - y₁|) := by
  have hxlip :
      |oneCoordJxx (fun u v : ℝ => borellJRegularized ρ δ u v) x₂ y₂ -
          oneCoordJxx (fun u v : ℝ => borellJRegularized ρ δ u v) x₁ y₂|
        ≤ C₃ * |x₂ - x₁| :=
    borellJRegularized_oneCoordJxx_lipschitz_x_of_compactThirdPartialControl
      hρ_abs hcontrol.third hδ_pos hδ_lt hx₁ hx₂ hy₂
  have hylip :
      |oneCoordJxx (fun u v : ℝ => borellJRegularized ρ δ u v) x₁ y₂ -
          oneCoordJxx (fun u v : ℝ => borellJRegularized ρ δ u v) x₁ y₁|
        ≤ C₃ * |y₂ - y₁| :=
    borellJRegularized_oneCoordJxx_lipschitz_y_of_compactThirdPartialControl
      hρ_abs hcontrol.third hδ_pos hδ_lt hx₁ hy₁ hy₂
  calc
    |oneCoordJxx (fun u v : ℝ => borellJRegularized ρ δ u v) x₂ y₂ -
        oneCoordJxx (fun u v : ℝ => borellJRegularized ρ δ u v) x₁ y₁|
        =
      |(oneCoordJxx (fun u v : ℝ => borellJRegularized ρ δ u v) x₂ y₂ -
          oneCoordJxx (fun u v : ℝ => borellJRegularized ρ δ u v) x₁ y₂) +
        (oneCoordJxx (fun u v : ℝ => borellJRegularized ρ δ u v) x₁ y₂ -
          oneCoordJxx (fun u v : ℝ => borellJRegularized ρ δ u v) x₁ y₁)| := by
        congr 1
        ring
    _ ≤
      |oneCoordJxx (fun u v : ℝ => borellJRegularized ρ δ u v) x₂ y₂ -
          oneCoordJxx (fun u v : ℝ => borellJRegularized ρ δ u v) x₁ y₂| +
        |oneCoordJxx (fun u v : ℝ => borellJRegularized ρ δ u v) x₁ y₂ -
          oneCoordJxx (fun u v : ℝ => borellJRegularized ρ δ u v) x₁ y₁| :=
        abs_add_le _ _
    _ ≤ C₃ * |x₂ - x₁| + C₃ * |y₂ - y₁| :=
        add_le_add hxlip hylip
    _ = C₃ * (|x₂ - x₁| + |y₂ - y₁|) := by
        ring

/--
The compact third-partial bounds make the second diagonal Hessian entry
Lipschitz on the whole regularized unit square.
-/
theorem RegularizedBorellCompactDerivativeControls.oneCoordJyy_lipschitz_unitSquare
    {ρ δ C₃ c₀ x₁ x₂ y₁ y₂ : ℝ}
    (hcontrol : RegularizedBorellCompactDerivativeControls ρ δ C₃ c₀)
    (hρ_abs : |ρ| < 1)
    (hδ_pos : 0 < δ)
    (hδ_lt : δ < 1 / 2)
    (hx₁ : x₁ ∈ Set.Icc (0 : ℝ) 1)
    (hx₂ : x₂ ∈ Set.Icc (0 : ℝ) 1)
    (hy₁ : y₁ ∈ Set.Icc (0 : ℝ) 1)
    (hy₂ : y₂ ∈ Set.Icc (0 : ℝ) 1) :
    |oneCoordJyy (fun u v : ℝ => borellJRegularized ρ δ u v) x₂ y₂ -
        oneCoordJyy (fun u v : ℝ => borellJRegularized ρ δ u v) x₁ y₁|
      ≤ C₃ * (|x₂ - x₁| + |y₂ - y₁|) := by
  have hxlip :
      |oneCoordJyy (fun u v : ℝ => borellJRegularized ρ δ u v) x₂ y₂ -
          oneCoordJyy (fun u v : ℝ => borellJRegularized ρ δ u v) x₁ y₂|
        ≤ C₃ * |x₂ - x₁| :=
    borellJRegularized_oneCoordJyy_lipschitz_x_of_compactThirdPartialControl
      hρ_abs hcontrol.third hδ_pos hδ_lt hx₁ hx₂ hy₂
  have hylip :
      |oneCoordJyy (fun u v : ℝ => borellJRegularized ρ δ u v) x₁ y₂ -
          oneCoordJyy (fun u v : ℝ => borellJRegularized ρ δ u v) x₁ y₁|
        ≤ C₃ * |y₂ - y₁| :=
    borellJRegularized_oneCoordJyy_lipschitz_y_of_compactThirdPartialControl
      hρ_abs hcontrol.third hδ_pos hδ_lt hx₁ hy₁ hy₂
  calc
    |oneCoordJyy (fun u v : ℝ => borellJRegularized ρ δ u v) x₂ y₂ -
        oneCoordJyy (fun u v : ℝ => borellJRegularized ρ δ u v) x₁ y₁|
        =
      |(oneCoordJyy (fun u v : ℝ => borellJRegularized ρ δ u v) x₂ y₂ -
          oneCoordJyy (fun u v : ℝ => borellJRegularized ρ δ u v) x₁ y₂) +
        (oneCoordJyy (fun u v : ℝ => borellJRegularized ρ δ u v) x₁ y₂ -
          oneCoordJyy (fun u v : ℝ => borellJRegularized ρ δ u v) x₁ y₁)| := by
        congr 1
        ring
    _ ≤
      |oneCoordJyy (fun u v : ℝ => borellJRegularized ρ δ u v) x₂ y₂ -
          oneCoordJyy (fun u v : ℝ => borellJRegularized ρ δ u v) x₁ y₂| +
        |oneCoordJyy (fun u v : ℝ => borellJRegularized ρ δ u v) x₁ y₂ -
          oneCoordJyy (fun u v : ℝ => borellJRegularized ρ δ u v) x₁ y₁| :=
        abs_add_le _ _
    _ ≤ C₃ * |x₂ - x₁| + C₃ * |y₂ - y₁| :=
        add_le_add hxlip hylip
    _ = C₃ * (|x₂ - x₁| + |y₂ - y₁|) := by
        ring

/--
The compact mixed-partial derivative bounds give a two-coordinate Lipschitz
bound for the regularized mixed Hessian entry on the unit square.
-/
theorem RegularizedBorellCompactDerivativeControls.mixedXY_lipschitz_unitSquare
    {ρ δ C₃ c₀ x₁ x₂ y₁ y₂ : ℝ}
    (hcontrol : RegularizedBorellCompactDerivativeControls ρ δ C₃ c₀)
    (hδ_pos : 0 < δ)
    (hδ_lt : δ < 1 / 2)
    (hx₁ : x₁ ∈ Set.Icc (0 : ℝ) 1)
    (hx₂ : x₂ ∈ Set.Icc (0 : ℝ) 1)
    (hy₁ : y₁ ∈ Set.Icc (0 : ℝ) 1)
    (hy₂ : y₂ ∈ Set.Icc (0 : ℝ) 1) :
    |borellJRegularizedMixedXY ρ δ x₂ y₂ -
        borellJRegularizedMixedXY ρ δ x₁ y₁|
      ≤ C₃ * (|x₂ - x₁| + |y₂ - y₁|) := by
  have hxlip :
      |borellJRegularizedMixedXY ρ δ x₂ y₂ -
          borellJRegularizedMixedXY ρ δ x₁ y₂|
        ≤ C₃ * |x₂ - x₁| :=
    borellJRegularizedMixedXY_lipschitz_x_of_compactMixedPartialControl
      hcontrol.mixed hδ_pos hδ_lt hx₁ hx₂ hy₂
  have hylip :
      |borellJRegularizedMixedXY ρ δ x₁ y₂ -
          borellJRegularizedMixedXY ρ δ x₁ y₁|
        ≤ C₃ * |y₂ - y₁| :=
    borellJRegularizedMixedXY_lipschitz_y_of_compactMixedPartialControl
      hcontrol.mixed hδ_pos hδ_lt hx₁ hy₁ hy₂
  calc
    |borellJRegularizedMixedXY ρ δ x₂ y₂ -
        borellJRegularizedMixedXY ρ δ x₁ y₁|
        =
      |(borellJRegularizedMixedXY ρ δ x₂ y₂ -
          borellJRegularizedMixedXY ρ δ x₁ y₂) +
        (borellJRegularizedMixedXY ρ δ x₁ y₂ -
          borellJRegularizedMixedXY ρ δ x₁ y₁)| := by
        congr 1
        ring
    _ ≤
      |borellJRegularizedMixedXY ρ δ x₂ y₂ -
          borellJRegularizedMixedXY ρ δ x₁ y₂| +
        |borellJRegularizedMixedXY ρ δ x₁ y₂ -
          borellJRegularizedMixedXY ρ δ x₁ y₁| :=
        abs_add_le _ _
    _ ≤ C₃ * |x₂ - x₁| + C₃ * |y₂ - y₁| :=
        add_le_add hxlip hylip
    _ = C₃ * (|x₂ - x₁| + |y₂ - y₁|) := by
        ring

/--
Base-point form of the compact `Jxy` Lipschitz estimate.  This is the local
bound used before integrating `Jxy` over the mixed rectangle.
-/
theorem RegularizedBorellCompactDerivativeControls.mixedXY_lipschitz_increment
    {ρ δ C₃ c₀ x y a b : ℝ}
    (hcontrol : RegularizedBorellCompactDerivativeControls ρ δ C₃ c₀)
    (hδ_pos : 0 < δ)
    (hδ_lt : δ < 1 / 2)
    (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1)
    (hxa : x + a ∈ Set.Icc (0 : ℝ) 1)
    (hyb : y + b ∈ Set.Icc (0 : ℝ) 1) :
    |borellJRegularizedMixedXY ρ δ (x + a) (y + b) -
        borellJRegularizedMixedXY ρ δ x y|
      ≤ C₃ * (|a| + |b|) := by
  have h :=
    hcontrol.mixedXY_lipschitz_unitSquare
      (ρ := ρ) (δ := δ) (C₃ := C₃) (c₀ := c₀)
      hδ_pos hδ_lt hx hxa hy hyb
  simpa [add_sub_cancel_left] using h

/--
For every `0 < ρ < 1` and `0 < δ < 1/2`, the regularized Borell comparison
has one compact third-order constant and one compact strong-concavity constant
valid on the whole unit square.
-/
theorem exists_regularizedBorellCompactDerivativeControls
    {ρ δ : ℝ}
    (hρ_pos : 0 < ρ)
    (hρ_lt : ρ < 1)
    (hδ_pos : 0 < δ)
    (hδ_lt : δ < 1 / 2) :
    ∃ C₃ c₀ : ℝ,
      RegularizedBorellCompactDerivativeControls ρ δ C₃ c₀ := by
  have hρ_abs : |ρ| < 1 := by
    rw [abs_of_pos hρ_pos]
    exact hρ_lt
  rcases exists_borellJRegularized_compactThirdPartialControl
      (ρ := ρ) (δ := δ) hδ_pos hδ_lt with
    ⟨Cthird, hthird⟩
  rcases exists_borellJRegularized_compactMixedPartialControl
      (ρ := ρ) (δ := δ) hδ_pos hδ_lt with
    ⟨Cmixed, hmixed⟩
  rcases exists_borellJRegularized_globalStrongConcavityConstant
      hρ_abs hρ_pos hδ_pos hδ_lt with
    ⟨c₀, hc₀, hstrongX, hstrongY⟩
  let C₃ : ℝ := max Cthird Cmixed
  refine ⟨C₃, c₀, ?_⟩
  refine
    { third := ?_
      mixed := ?_
      c0_pos := hc₀
      strongX := hstrongX
      strongY := hstrongY }
  · exact hthird.mono (le_max_left _ _)
  · exact hmixed.mono (le_max_right _ _)

/--
The remaining compact-calculus theorem needed to turn the derivative package
above into the pointwise Taylor/concavity/mixed-difference package consumed by
the Doob replacement theorem.

This is deliberately a single paper-facing proposition rather than several
thin adapters: proving it means proving the local Taylor theorem for
`J_{ρ,δ}` on `[0,1]^2`, including the mixed second-difference estimate from
the compact third-partial controls.
-/
def RegularizedBorellCompactPointwiseCalculus : Prop :=
  ∀ {ρ δ C₃ c₀ : ℝ},
    (0 < ρ ∧ ρ < 1) →
    0 < δ →
    δ < 1 / 2 →
    RegularizedBorellCompactDerivativeControls ρ δ C₃ c₀ →
      RegularizedBorellUnitSquarePointwiseTaylorConcavityControls ρ δ C₃ c₀

/--
Smoothed Doob no-common existence from the two genuine analytic inputs left
after compact Borell constants are internalized.

For each scalar package selected by the proof, compactness supplies `C₃` and
`c₀`; the first hypothesis proves the local pointwise Taylor calculus from
those compact derivative controls, and the second supplies the dimension-free
smoothed Doob variance-profile estimate for the selected smoothing factor.
-/
theorem smoothedDoobNoCommonExists_of_compactBorellCalculus_andVarianceProfile
    {q : ℕ} [NeZero q] {rho : ℝ}
    (hq : 2 ≤ q)
    (hrho : 0 < rho ∧ rho < 1)
    (compactCalculus : RegularizedBorellCompactPointwiseCalculus)
    (varianceProfile :
      ∀ {lam : ℝ},
        (0 ≤ lam ∧ lam ≤ 1) →
          ∃ H varianceH : ℝ,
            0 < H ∧
              0 ≤ varianceH ∧
              (q : ℝ) * varianceH ≤ H ∧
              SmoothedDoobUniformVarianceProfileBound q lam varianceH) :
    SmoothedDoobNoCommonExistsQary q rho := by
  refine
    smoothedDoobNoCommonExists_of_unitSquarePointwiseControls_andVarianceProfile
      (q := q) (rho := rho) hq hrho ?_
  intro rhoPrime lam delta hrhoPrime hlam hdelta_pos hdelta_lt
  rcases exists_regularizedBorellCompactDerivativeControls
      (ρ := rhoPrime) (δ := delta)
      hrhoPrime.1 hrhoPrime.2 hdelta_pos hdelta_lt with
    ⟨C₃, c₀, hcompact⟩
  rcases varianceProfile hlam with
    ⟨H, varianceH, hHpos, hvarianceH, hHbound, hvariance⟩
  refine
    ⟨C₃, c₀, H, varianceH, hHpos, hvarianceH, hHbound, ?_, hvariance⟩
  exact compactCalculus hrhoPrime hdelta_pos hdelta_lt hcompact

end

end UniqueGames.ConstantRegime
