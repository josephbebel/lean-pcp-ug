import UniqueGames.ConstantRegime.InfluenceList.Doob.TailProfileBound

/-!
# UniqueGames.ConstantRegime.InfluenceList.Doob.LocalFiberReplacement

Local pointwise-mixed-difference fiber replacement for the smoothed Doob route.

The older Doob fiber replacement theorem consumes `XMixedPartialControl`, whose
fields are global in the unused directions.  The paper only needs compact
control on the coordinate segments swept inside `[0,1]^2`.  This file exposes a
local pointwise mixed-difference contract and proves the same one-coordinate
Doob replacement step from it.
-/

namespace UniqueGames.ConstantRegime
open Gaussian

open scoped BigOperators

noncomputable section

/--
Local analytic controls at one regularized-Borell base point.

The mixed field is exactly the pointwise estimate
`K(a,b) = Jxy ab + O(|a|²|b| + |a||b|²)` for moves whose endpoints remain in
the unit square.
-/
structure RegularizedBorellLocalPointwiseControls
    (ρ δ C₃ x y : ℝ) : Prop where
  xTaylor :
    MooIccThirdDerivBound
      (fun z : ℝ => borellJRegularized ρ δ z y) 0 1 C₃
  yTaylor :
    MooIccThirdDerivBound
      (fun z : ℝ => borellJRegularized ρ δ x z) 0 1 C₃
  mixedPoint :
    ∀ a b : ℝ,
      x + a ∈ Set.Icc (0 : ℝ) 1 →
      y + b ∈ Set.Icc (0 : ℝ) 1 →
        mixedSecondDifference
            (fun u v : ℝ => borellJRegularized ρ δ u v) x y a b
          ≤
        borellJRegularizedMixedXY ρ δ x y * (a * b) +
          C₃ * (|a| ^ (2 : ℕ) * |b| + |a| * |b| ^ (2 : ℕ))

/--
Fully pointwise local analytic controls at one regularized-Borell base point.

This is the theorem-facing form we ultimately want from compactness: pure
Taylor bounds, separated-branch strong-concavity bounds, and the mixed
second-difference estimate only for moves whose endpoints stay in `[0,1]`.
It avoids assuming that the regularized Borell sections are globally `C³` on
all of `ℝ`.
-/
structure RegularizedBorellLocalPointwiseTaylorConcavityControls
    (ρ δ C₃ c₀ x y : ℝ) : Prop where
  pureTaylorX :
    ∀ a : ℝ,
      x + a ∈ Set.Icc (0 : ℝ) 1 →
        borellJRegularized ρ δ (x + a) y -
            borellJRegularized ρ δ x y
          ≤
        oneCoordJx (fun u v : ℝ => borellJRegularized ρ δ u v) x y * a +
          (1 / 2) *
            oneCoordJxx (fun u v : ℝ => borellJRegularized ρ δ u v) x y *
              a ^ (2 : ℕ) +
          C₃ * |a| ^ (3 : ℕ)
  pureTaylorY :
    ∀ b : ℝ,
      y + b ∈ Set.Icc (0 : ℝ) 1 →
        borellJRegularized ρ δ x (y + b) -
            borellJRegularized ρ δ x y
          ≤
        oneCoordJy (fun u v : ℝ => borellJRegularized ρ δ u v) x y * b +
          (1 / 2) *
            oneCoordJyy (fun u v : ℝ => borellJRegularized ρ δ u v) x y *
              b ^ (2 : ℕ) +
          C₃ * |b| ^ (3 : ℕ)
  pureConcaveX :
    ∀ a : ℝ,
      x + a ∈ Set.Icc (0 : ℝ) 1 →
        borellJRegularized ρ δ (x + a) y -
            borellJRegularized ρ δ x y
          ≤
        oneCoordJx (fun u v : ℝ => borellJRegularized ρ δ u v) x y * a -
          (c₀ / 2) * a ^ (2 : ℕ)
  pureConcaveY :
    ∀ b : ℝ,
      y + b ∈ Set.Icc (0 : ℝ) 1 →
        borellJRegularized ρ δ x (y + b) -
            borellJRegularized ρ δ x y
          ≤
        oneCoordJy (fun u v : ℝ => borellJRegularized ρ δ u v) x y * b -
          (c₀ / 2) * b ^ (2 : ℕ)
  mixedPoint :
    ∀ a b : ℝ,
      x + a ∈ Set.Icc (0 : ℝ) 1 →
      y + b ∈ Set.Icc (0 : ℝ) 1 →
        mixedSecondDifference
            (fun u v : ℝ => borellJRegularized ρ δ u v) x y a b
          ≤
        borellJRegularizedMixedXY ρ δ x y * (a * b) +
          C₃ * (|a| ^ (2 : ℕ) * |b| + |a| * |b| ^ (2 : ℕ))

/--
Interval pure Taylor bounds, coordinate Hessian upper bounds, and a pointwise
mixed second-difference estimate imply the fully pointwise local control
package.

This theorem is the migration path from the older interval-Taylor API to the
new endpoint API that no longer exposes smoothness assumptions in the Doob
fiber replacement theorem itself.
-/
theorem regularizedBorellLocalPointwiseTaylorConcavityControls_of_IccTaylor_secondDeriv_mixed
    {ρ δ C₃ c₀ x y : ℝ}
    (hJxTaylor :
      MooIccThirdDerivBound
        (fun z : ℝ => borellJRegularized ρ δ z y) 0 1 C₃)
    (hJyTaylor :
      MooIccThirdDerivBound
        (fun z : ℝ => borellJRegularized ρ δ x z) 0 1 C₃)
    (hx_mem : x ∈ Set.Icc (0 : ℝ) 1)
    (hy_mem : y ∈ Set.Icc (0 : ℝ) 1)
    (hJxx_upper :
      ∀ z : ℝ, z ∈ Set.Icc (0 : ℝ) 1 →
        iteratedDeriv 2 (fun w : ℝ => borellJRegularized ρ δ w y) z ≤ -c₀)
    (hJyy_upper :
      ∀ z : ℝ, z ∈ Set.Icc (0 : ℝ) 1 →
        iteratedDeriv 2 (fun w : ℝ => borellJRegularized ρ δ x w) z ≤ -c₀)
    (hmixed :
      ∀ a b : ℝ,
        x + a ∈ Set.Icc (0 : ℝ) 1 →
        y + b ∈ Set.Icc (0 : ℝ) 1 →
          mixedSecondDifference
              (fun u v : ℝ => borellJRegularized ρ δ u v) x y a b
            ≤
          borellJRegularizedMixedXY ρ δ x y * (a * b) +
            C₃ * (|a| ^ (2 : ℕ) * |b| + |a| * |b| ^ (2 : ℕ))) :
    RegularizedBorellLocalPointwiseTaylorConcavityControls ρ δ C₃ c₀ x y where
  pureTaylorX := by
    intro a hxa
    exact firstCoordinatePureTaylorPointwise_le_of_segmentThirdDerivBound
      (J := fun u v : ℝ => borellJRegularized ρ δ u v)
      (x := x) (y := y) (a := a) (M := C₃)
      (segmentThirdDerivBound_of_Icc
        (φ := fun z : ℝ => borellJRegularized ρ δ z y)
        hJxTaylor hx_mem hxa)
  pureTaylorY := by
    intro b hyb
    exact secondCoordinatePureTaylorPointwise_le_of_segmentThirdDerivBound
      (J := fun u v : ℝ => borellJRegularized ρ δ u v)
      (x := x) (y := y) (b := b) (M := C₃)
      (segmentThirdDerivBound_of_Icc
        (φ := fun z : ℝ => borellJRegularized ρ δ x z)
        hJyTaylor hy_mem hyb)
  pureConcaveX := by
    intro a hxa
    exact firstCoordinateSecondDerivUpperPointwise_le
      (J := fun u v : ℝ => borellJRegularized ρ δ u v)
      (l := 0) (r := 1) (x := x) (y := y) (a := a) (c := c₀)
      (hJxTaylor.contDiff.of_le (by norm_num))
      hJxx_upper hx_mem hxa
  pureConcaveY := by
    intro b hyb
    exact secondCoordinateSecondDerivUpperPointwise_le
      (J := fun u v : ℝ => borellJRegularized ρ δ u v)
      (l := 0) (r := 1) (x := x) (y := y) (b := b) (c := c₀)
      (hJyTaylor.contDiff.of_le (by norm_num))
      hJyy_upper hy_mem hyb
  mixedPoint := hmixed

/--
Uniform one-coordinate Doob replacement from compact regularized-Borell
constants and local pointwise mixed-difference controls.
-/
theorem longCodeDoobFiberReplacementStep_of_uniformBorellPointwiseControls
    {q R : ℕ} [NeZero q] {ρ δ C C₃ c₀ Cxy : ℝ}
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (hρ_pos : 0 < ρ)
    (hρ_lt : ρ < 1)
    (hδ_pos : 0 < δ)
    (hδ_lt : δ < 1 / 2)
    (hc₀ : 0 < c₀)
    (hCxy : 0 < Cxy)
    (hC_bound :
      oneCoordinateReplacementConstant C₃ (q : ℝ) c₀ (Cxy * ρ) ≤ C)
    (hJxy_bound :
      ∀ x y : ℝ,
        x ∈ Set.Icc (0 : ℝ) 1 →
        y ∈ Set.Icc (0 : ℝ) 1 →
          borellJRegularizedMixedXY ρ δ x y ≤ Cxy)
    (hJxx_upper :
      ∀ z y : ℝ,
        z ∈ Set.Icc (0 : ℝ) 1 →
        y ∈ Set.Icc (0 : ℝ) 1 →
          iteratedDeriv 2 (fun w : ℝ => borellJRegularized ρ δ w y) z ≤ -c₀)
    (hJyy_upper :
      ∀ x z : ℝ,
        x ∈ Set.Icc (0 : ℝ) 1 →
        z ∈ Set.Icc (0 : ℝ) 1 →
          iteratedDeriv 2 (fun w : ℝ => borellJRegularized ρ δ x w) z ≤ -c₀)
    (F G : LongCodeRealFunc q R)
    (hF : ∀ x : LongCodePoint q R, F x ∈ Set.Icc (0 : ℝ) 1)
    (hG : ∀ y : LongCodePoint q R, G y ∈ Set.Icc (0 : ℝ) 1)
    (hcontrols :
      ∀ k : ℕ, k < R →
        ∀ xy : LongCodePoint q R × LongCodePoint q R,
          RegularizedBorellLocalPointwiseControls ρ δ C₃
            (longCodeDoobFiberBase (q := q) (R := R) k F xy.1)
            (longCodeDoobFiberBase (q := q) (R := R) k G xy.2)) :
    LongCodeDoobFiberReplacementStep ρ δ C hρ F G := by
  intro k hk xy
  let x₀ : ℝ := longCodeDoobFiberBase (q := q) (R := R) k F xy.1
  let y₀ : ℝ := longCodeDoobFiberBase (q := q) (R := R) k G xy.2
  let A : LongCodeValue q → ℝ :=
    longCodeDoobFiberIncrement (q := q) (R := R) k hk F xy.1
  let B : LongCodeValue q → ℝ :=
    longCodeDoobFiberIncrement (q := q) (R := R) k hk G xy.2
  let mass := longCodeCoordPairMass (q := q) ρ hρ
  have hlocal :
      RegularizedBorellLocalPointwiseControls ρ δ C₃ x₀ y₀ := by
    simpa [x₀, y₀] using hcontrols k hk xy
  have hx_mem : x₀ ∈ Set.Icc (0 : ℝ) 1 := by
    exact longCodeDoobReveal_mem_Icc
      (q := q) (R := R) k F hF xy.1
  have hy_mem : y₀ ∈ Set.Icc (0 : ℝ) 1 := by
    exact longCodeDoobReveal_mem_Icc
      (q := q) (R := R) k G hG xy.2
  have hAmean : mass.leftAvg A = 0 := by
    rw [longCodeCoordPairMass_leftAvg_eq_uniform (q := q) (ρ := ρ) hρ A]
    exact longCodeDoobFiberIncrement_mean_zero
      (q := q) (R := R) k hk F xy.1
  have hBmean : mass.rightAvg B = 0 := by
    rw [longCodeCoordPairMass_rightAvg_eq_uniform (q := q) (ρ := ρ) hρ B]
    exact longCodeDoobFiberIncrement_mean_zero
      (q := q) (R := R) k hk G xy.2
  have hA2 :
      mass.leftSecondMoment A =
        longCodeDoobFiberVariance (q := q) (R := R) k hk F xy.1 := by
    rw [longCodeCoordPairMass_leftSecondMoment_eq_uniform
      (q := q) (ρ := ρ) hρ A]
    rfl
  have hB2 :
      mass.rightSecondMoment B =
        longCodeDoobFiberVariance (q := q) (R := R) k hk G xy.2 := by
    rw [longCodeCoordPairMass_rightSecondMoment_eq_uniform
      (q := q) (ρ := ρ) hρ B]
    rfl
  have hα_nonneg :
      0 ≤ longCodeDoobFiberVariance (q := q) (R := R) k hk F xy.1 := by
    rw [← hA2]
    exact mass.secondMoment_nonneg (fun ab : LongCodeValue q × LongCodeValue q => A ab.1)
  have hβ_nonneg :
      0 ≤ longCodeDoobFiberVariance (q := q) (R := R) k hk G xy.2 := by
    rw [← hB2]
    exact mass.secondMoment_nonneg (fun ab : LongCodeValue q × LongCodeValue q => B ab.2)
  have hK : 0 ≤ (q : ℝ) := by
    exact_mod_cast Nat.zero_le q
  rcases longCodeCoordPairMass_fourthMomentBounds
      (q := q) (ρ := ρ) hρ A B hA2 hB2 with
    ⟨hA4, hB4⟩
  have hA_range :
      ∀ u : LongCodeValue q, x₀ + A u ∈ Set.Icc (0 : ℝ) 1 := by
    intro u
    have hend :=
      longCodeDoobFiberEndpoint_mem_Icc
        (q := q) (R := R) k hk F hF xy.1 u
    simpa [x₀, A] using
      (longCodeDoobFiberBase_add_increment
        (q := q) (R := R) k hk F xy.1 u ▸ hend)
  have hB_range :
      ∀ v : LongCodeValue q, y₀ + B v ∈ Set.Icc (0 : ℝ) 1 := by
    intro v
    have hend :=
      longCodeDoobFiberEndpoint_mem_Icc
        (q := q) (R := R) k hk G hG xy.2 v
    simpa [y₀, B] using
      (longCodeDoobFiberBase_add_increment
        (q := q) (R := R) k hk G xy.2 v ▸ hend)
  have hρ_abs : |ρ| < 1 := by
    rw [abs_of_pos hρ_pos]
    exact hρ_lt
  have hJxSec :
      ContDiff ℝ 2 (fun z : ℝ => borellJRegularized ρ δ z y₀) :=
    hlocal.xTaylor.contDiff.of_le (by norm_num)
  have hJySec :
      ContDiff ℝ 2 (fun z : ℝ => borellJRegularized ρ δ x₀ z) :=
    hlocal.yTaylor.contDiff.of_le (by norm_num)
  have hstrongX :
      StrongConcaveOn (Set.Icc (0 : ℝ) 1) c₀
        (fun z : ℝ => borellJRegularized ρ δ z y₀) :=
    strongConcaveOn_Icc_of_secondDeriv_le hJxSec
      (fun z hz => hJxx_upper z y₀ hz hy_mem)
  have hstrongY :
      StrongConcaveOn (Set.Icc (0 : ℝ) 1) c₀
        (fun z : ℝ => borellJRegularized ρ δ x₀ z) :=
    strongConcaveOn_Icc_of_secondDeriv_le hJySec
      (fun z hz => hJyy_upper x₀ z hx_mem hz)
  have hdiffX :
      DifferentiableAt ℝ (fun z : ℝ => borellJRegularized ρ δ z y₀) x₀ :=
    (hJxSec.differentiable (by norm_num)).differentiableAt
  have hdiffY :
      DifferentiableAt ℝ (fun z : ℝ => borellJRegularized ρ δ x₀ z) y₀ :=
    (hJySec.differentiable (by norm_num)).differentiableAt
  have hpureConcaveA :
      ∀ u : LongCodeValue q,
        borellJRegularized ρ δ (x₀ + A u) y₀ -
            borellJRegularized ρ δ x₀ y₀
          ≤
        oneCoordJx (fun u v : ℝ => borellJRegularized ρ δ u v) x₀ y₀ *
            A u -
          (c₀ / 2) * A u ^ (2 : ℕ) := by
    intro u
    exact firstCoordinateStrongConcavityPointwise_le
      (J := fun u v : ℝ => borellJRegularized ρ δ u v)
      (x := x₀) (y := y₀) (a := A u) (c := c₀)
      hstrongX hx_mem (hA_range u) hdiffX
  have hpureConcaveB :
      ∀ v : LongCodeValue q,
        borellJRegularized ρ δ x₀ (y₀ + B v) -
            borellJRegularized ρ δ x₀ y₀
          ≤
        oneCoordJy (fun u v : ℝ => borellJRegularized ρ δ u v) x₀ y₀ *
            B v -
          (c₀ / 2) * B v ^ (2 : ℕ) := by
    intro v
    exact secondCoordinateStrongConcavityPointwise_le
      (J := fun u v : ℝ => borellJRegularized ρ δ u v)
      (x := x₀) (y := y₀) (b := B v) (c := c₀)
      hstrongY hy_mem (hB_range v) hdiffY
  have hstep₀ :
      mass.avg (fun ab : LongCodeValue q × LongCodeValue q =>
          borellJRegularized ρ δ (x₀ + A ab.1) (y₀ + B ab.2))
        ≤
      borellJRegularized ρ δ x₀ y₀ +
        oneCoordinateReplacementConstant C₃ (q : ℝ) c₀ (Cxy * ρ) *
          commonInfluenceError
            (longCodeDoobFiberVariance (q := q) (R := R) k hk F xy.1)
            (longCodeDoobFiberVariance (q := q) (R := R) k hk G xy.2) := by
    exact
      mass.pairOneCoordinateReplacement_le_of_maxCorr_IccTaylorConcavity_fourthMoment
        (J := fun u v : ℝ => borellJRegularized ρ δ u v)
        (x := x₀) (y := y₀) (A := A) (B := B)
        (lx := 0) (rx := 1) (ly := 0) (ry := 1)
        (Jxy := borellJRegularizedMixedXY ρ δ x₀ y₀)
        (JxyBound := Cxy) (ρ := ρ)
        (α := longCodeDoobFiberVariance (q := q) (R := R) k hk F xy.1)
        (β := longCodeDoobFiberVariance (q := q) (R := R) k hk G xy.2)
        (cov := mass.pairProductAvg A B)
        (C₃ := C₃) (K := (q : ℝ)) (c₀ := c₀)
        (longCodeCoordPairMass_pairMaximalCorrelationAtMost
          (q := q) (ρ := ρ) hρ)
        hα_nonneg hβ_nonneg hK hc₀ hCxy hρ_pos
        hAmean hBmean hA2 hB2 rfl
        (borellJRegularizedMixedXY_nonneg hρ_abs)
        (hJxy_bound x₀ y₀ hx_mem hy_mem)
        (borellJRegularized_hessian_quadratic_nonpos
          hρ_abs (le_of_lt hρ_pos) hδ_pos hδ_lt
          ⟨hx_mem.1, hx_mem.2⟩ ⟨hy_mem.1, hy_mem.2⟩)
        hA4 hB4 hlocal.xTaylor hlocal.yTaylor
        hx_mem hy_mem hA_range hB_range
        hpureConcaveA hpureConcaveB
        (fun ab =>
          hlocal.mixedPoint (A ab.1) (B ab.2)
            (hA_range ab.1) (hB_range ab.2))
  have hcommon_nonneg :
      0 ≤
        commonInfluenceError
          (longCodeDoobFiberVariance (q := q) (R := R) k hk F xy.1)
          (longCodeDoobFiberVariance (q := q) (R := R) k hk G xy.2) :=
    commonInfluenceError_nonneg hα_nonneg hβ_nonneg
  have hscale :
      oneCoordinateReplacementConstant C₃ (q : ℝ) c₀ (Cxy * ρ) *
          commonInfluenceError
            (longCodeDoobFiberVariance (q := q) (R := R) k hk F xy.1)
            (longCodeDoobFiberVariance (q := q) (R := R) k hk G xy.2)
        ≤
      C *
          commonInfluenceError
            (longCodeDoobFiberVariance (q := q) (R := R) k hk F xy.1)
            (longCodeDoobFiberVariance (q := q) (R := R) k hk G xy.2) :=
    mul_le_mul_of_nonneg_right hC_bound hcommon_nonneg
  have hstep :
      mass.avg (fun ab : LongCodeValue q × LongCodeValue q =>
          borellJRegularized ρ δ (x₀ + A ab.1) (y₀ + B ab.2))
        ≤
      borellJRegularized ρ δ x₀ y₀ +
        C *
          commonInfluenceError
            (longCodeDoobFiberVariance (q := q) (R := R) k hk F xy.1)
            (longCodeDoobFiberVariance (q := q) (R := R) k hk G xy.2) := by
    linarith
  simpa [mass, x₀, y₀, A, B, longCodeDoobFiberCommonInfluenceError,
    longCodeDoobFiberBase_add_increment]
    using hstep

/--
Uniform one-coordinate Doob replacement from fully pointwise regularized-Borell
Taylor, concavity, and mixed-difference controls.

Compared with `longCodeDoobFiberReplacementStep_of_uniformBorellPointwiseControls`,
this theorem no longer asks for globally smooth scalar sections.  It is the
right endpoint for the compact local Taylor proof: all analytic input is
restricted to actual Doob fiber moves inside `[0,1]^2`.
-/
theorem longCodeDoobFiberReplacementStep_of_uniformBorellPointwiseTaylorControls
    {q R : ℕ} [NeZero q] {ρ δ C C₃ c₀ Cxy : ℝ}
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (hρ_pos : 0 < ρ)
    (hρ_lt : ρ < 1)
    (hδ_pos : 0 < δ)
    (hδ_lt : δ < 1 / 2)
    (hC₃ : 0 ≤ C₃)
    (hc₀ : 0 < c₀)
    (hCxy : 0 < Cxy)
    (hC_bound :
      oneCoordinateReplacementConstant C₃ (q : ℝ) c₀ (Cxy * ρ) ≤ C)
    (hJxy_bound :
      ∀ x y : ℝ,
        x ∈ Set.Icc (0 : ℝ) 1 →
        y ∈ Set.Icc (0 : ℝ) 1 →
          borellJRegularizedMixedXY ρ δ x y ≤ Cxy)
    (F G : LongCodeRealFunc q R)
    (hF : ∀ x : LongCodePoint q R, F x ∈ Set.Icc (0 : ℝ) 1)
    (hG : ∀ y : LongCodePoint q R, G y ∈ Set.Icc (0 : ℝ) 1)
    (hcontrols :
      ∀ k : ℕ, k < R →
        ∀ xy : LongCodePoint q R × LongCodePoint q R,
          RegularizedBorellLocalPointwiseTaylorConcavityControls ρ δ C₃ c₀
            (longCodeDoobFiberBase (q := q) (R := R) k F xy.1)
            (longCodeDoobFiberBase (q := q) (R := R) k G xy.2)) :
    LongCodeDoobFiberReplacementStep ρ δ C hρ F G := by
  intro k hk xy
  let x₀ : ℝ := longCodeDoobFiberBase (q := q) (R := R) k F xy.1
  let y₀ : ℝ := longCodeDoobFiberBase (q := q) (R := R) k G xy.2
  let A : LongCodeValue q → ℝ :=
    longCodeDoobFiberIncrement (q := q) (R := R) k hk F xy.1
  let B : LongCodeValue q → ℝ :=
    longCodeDoobFiberIncrement (q := q) (R := R) k hk G xy.2
  let mass := longCodeCoordPairMass (q := q) ρ hρ
  have hlocal :
      RegularizedBorellLocalPointwiseTaylorConcavityControls ρ δ C₃ c₀ x₀ y₀ := by
    simpa [x₀, y₀] using hcontrols k hk xy
  have hx_mem : x₀ ∈ Set.Icc (0 : ℝ) 1 := by
    exact longCodeDoobReveal_mem_Icc
      (q := q) (R := R) k F hF xy.1
  have hy_mem : y₀ ∈ Set.Icc (0 : ℝ) 1 := by
    exact longCodeDoobReveal_mem_Icc
      (q := q) (R := R) k G hG xy.2
  have hAmean : mass.leftAvg A = 0 := by
    rw [longCodeCoordPairMass_leftAvg_eq_uniform (q := q) (ρ := ρ) hρ A]
    exact longCodeDoobFiberIncrement_mean_zero
      (q := q) (R := R) k hk F xy.1
  have hBmean : mass.rightAvg B = 0 := by
    rw [longCodeCoordPairMass_rightAvg_eq_uniform (q := q) (ρ := ρ) hρ B]
    exact longCodeDoobFiberIncrement_mean_zero
      (q := q) (R := R) k hk G xy.2
  have hA2 :
      mass.leftSecondMoment A =
        longCodeDoobFiberVariance (q := q) (R := R) k hk F xy.1 := by
    rw [longCodeCoordPairMass_leftSecondMoment_eq_uniform
      (q := q) (ρ := ρ) hρ A]
    rfl
  have hB2 :
      mass.rightSecondMoment B =
        longCodeDoobFiberVariance (q := q) (R := R) k hk G xy.2 := by
    rw [longCodeCoordPairMass_rightSecondMoment_eq_uniform
      (q := q) (ρ := ρ) hρ B]
    rfl
  have hα_nonneg :
      0 ≤ longCodeDoobFiberVariance (q := q) (R := R) k hk F xy.1 := by
    rw [← hA2]
    exact mass.secondMoment_nonneg (fun ab : LongCodeValue q × LongCodeValue q => A ab.1)
  have hβ_nonneg :
      0 ≤ longCodeDoobFiberVariance (q := q) (R := R) k hk G xy.2 := by
    rw [← hB2]
    exact mass.secondMoment_nonneg (fun ab : LongCodeValue q × LongCodeValue q => B ab.2)
  have hK : 0 ≤ (q : ℝ) := by
    exact_mod_cast Nat.zero_le q
  rcases longCodeCoordPairMass_fourthMomentBounds
      (q := q) (ρ := ρ) hρ A B hA2 hB2 with
    ⟨hA4, hB4⟩
  have hA_range :
      ∀ u : LongCodeValue q, x₀ + A u ∈ Set.Icc (0 : ℝ) 1 := by
    intro u
    have hend :=
      longCodeDoobFiberEndpoint_mem_Icc
        (q := q) (R := R) k hk F hF xy.1 u
    simpa [x₀, A] using
      (longCodeDoobFiberBase_add_increment
        (q := q) (R := R) k hk F xy.1 u ▸ hend)
  have hB_range :
      ∀ v : LongCodeValue q, y₀ + B v ∈ Set.Icc (0 : ℝ) 1 := by
    intro v
    have hend :=
      longCodeDoobFiberEndpoint_mem_Icc
        (q := q) (R := R) k hk G hG xy.2 v
    simpa [y₀, B] using
      (longCodeDoobFiberBase_add_increment
        (q := q) (R := R) k hk G xy.2 v ▸ hend)
  have hρ_abs : |ρ| < 1 := by
    rw [abs_of_pos hρ_pos]
    exact hρ_lt
  have hstep₀ :
      mass.avg (fun ab : LongCodeValue q × LongCodeValue q =>
          borellJRegularized ρ δ (x₀ + A ab.1) (y₀ + B ab.2))
        ≤
      borellJRegularized ρ δ x₀ y₀ +
        oneCoordinateReplacementConstant C₃ (q : ℝ) c₀ (Cxy * ρ) *
          commonInfluenceError
            (longCodeDoobFiberVariance (q := q) (R := R) k hk F xy.1)
            (longCodeDoobFiberVariance (q := q) (R := R) k hk G xy.2) := by
    exact
      mass.pairOneCoordinateReplacement_le_of_maxCorr_pointwiseTaylorConcavity_fourthMoment
        (J := fun u v : ℝ => borellJRegularized ρ δ u v)
        (x := x₀) (y := y₀) (A := A) (B := B)
        (Jx := oneCoordJx (fun u v : ℝ => borellJRegularized ρ δ u v) x₀ y₀)
        (Jy := oneCoordJy (fun u v : ℝ => borellJRegularized ρ δ u v) x₀ y₀)
        (Jxx := oneCoordJxx (fun u v : ℝ => borellJRegularized ρ δ u v) x₀ y₀)
        (Jxy := borellJRegularizedMixedXY ρ δ x₀ y₀)
        (Jyy := oneCoordJyy (fun u v : ℝ => borellJRegularized ρ δ u v) x₀ y₀)
        (JxyBound := Cxy) (ρ := ρ)
        (α := longCodeDoobFiberVariance (q := q) (R := R) k hk F xy.1)
        (β := longCodeDoobFiberVariance (q := q) (R := R) k hk G xy.2)
        (cov := mass.pairProductAvg A B)
        (C₃ := C₃) (K := (q : ℝ)) (c₀ := c₀)
        (longCodeCoordPairMass_pairMaximalCorrelationAtMost
          (q := q) (ρ := ρ) hρ)
        hα_nonneg hβ_nonneg hC₃ hK hc₀ hCxy hρ_pos
        hAmean hBmean hA2 hB2 rfl
        (borellJRegularizedMixedXY_nonneg hρ_abs)
        (hJxy_bound x₀ y₀ hx_mem hy_mem)
        (borellJRegularized_hessian_quadratic_nonpos
          hρ_abs (le_of_lt hρ_pos) hδ_pos hδ_lt
          ⟨hx_mem.1, hx_mem.2⟩ ⟨hy_mem.1, hy_mem.2⟩)
        hA4 hB4
        (fun u => hlocal.pureTaylorX (A u) (hA_range u))
        (fun v => hlocal.pureTaylorY (B v) (hB_range v))
        (fun u => hlocal.pureConcaveX (A u) (hA_range u))
        (fun v => hlocal.pureConcaveY (B v) (hB_range v))
        (fun ab =>
          hlocal.mixedPoint (A ab.1) (B ab.2)
            (hA_range ab.1) (hB_range ab.2))
  have hcommon_nonneg :
      0 ≤
        commonInfluenceError
          (longCodeDoobFiberVariance (q := q) (R := R) k hk F xy.1)
          (longCodeDoobFiberVariance (q := q) (R := R) k hk G xy.2) :=
    commonInfluenceError_nonneg hα_nonneg hβ_nonneg
  have hscale :
      oneCoordinateReplacementConstant C₃ (q : ℝ) c₀ (Cxy * ρ) *
          commonInfluenceError
            (longCodeDoobFiberVariance (q := q) (R := R) k hk F xy.1)
            (longCodeDoobFiberVariance (q := q) (R := R) k hk G xy.2)
        ≤
      C *
          commonInfluenceError
            (longCodeDoobFiberVariance (q := q) (R := R) k hk F xy.1)
            (longCodeDoobFiberVariance (q := q) (R := R) k hk G xy.2) :=
    mul_le_mul_of_nonneg_right hC_bound hcommon_nonneg
  have hstep :
      mass.avg (fun ab : LongCodeValue q × LongCodeValue q =>
          borellJRegularized ρ δ (x₀ + A ab.1) (y₀ + B ab.2))
        ≤
      borellJRegularized ρ δ x₀ y₀ +
        C *
          commonInfluenceError
            (longCodeDoobFiberVariance (q := q) (R := R) k hk F xy.1)
            (longCodeDoobFiberVariance (q := q) (R := R) k hk G xy.2) := by
    linarith
  simpa [mass, x₀, y₀, A, B, longCodeDoobFiberCommonInfluenceError,
    longCodeDoobFiberBase_add_increment]
    using hstep

/--
Compact mixed-derivative boundedness supplies the final replacement constant
for the fully pointwise Taylor/concavity Doob route, once a strong-concavity
constant `c₀` and the corresponding local pointwise controls have been proved.
-/
theorem exists_constant_longCodeDoobFiberReplacementStep_of_uniformPointwiseTaylorControls
    {q R : ℕ} [NeZero q] {ρ δ C₃ c₀ : ℝ}
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (hρ_pos : 0 < ρ)
    (hρ_lt : ρ < 1)
    (hδ_pos : 0 < δ)
    (hδ_lt : δ < 1 / 2)
    (hC₃ : 0 ≤ C₃)
    (hc₀ : 0 < c₀)
    (F G : LongCodeRealFunc q R)
    (hF : ∀ x : LongCodePoint q R, F x ∈ Set.Icc (0 : ℝ) 1)
    (hG : ∀ y : LongCodePoint q R, G y ∈ Set.Icc (0 : ℝ) 1)
    (hcontrols :
      ∀ k : ℕ, k < R →
        ∀ xy : LongCodePoint q R × LongCodePoint q R,
          RegularizedBorellLocalPointwiseTaylorConcavityControls ρ δ C₃ c₀
            (longCodeDoobFiberBase (q := q) (R := R) k F xy.1)
            (longCodeDoobFiberBase (q := q) (R := R) k G xy.2)) :
    ∃ C : ℝ, 0 ≤ C ∧ LongCodeDoobFiberReplacementStep ρ δ C hρ F G := by
  rcases exists_borellJRegularizedMixedXY_upperBound
      (ρ := ρ) (δ := δ) hδ_pos hδ_lt with
    ⟨Cxy, hCxy, hCxy_bound⟩
  let C : ℝ := oneCoordinateReplacementConstant C₃ (q : ℝ) c₀ (Cxy * ρ)
  refine ⟨C, ?_, ?_⟩
  · exact oneCoordinateReplacementConstant_nonneg hC₃ (by exact_mod_cast Nat.zero_le q)
  · exact
      longCodeDoobFiberReplacementStep_of_uniformBorellPointwiseTaylorControls
        (q := q) (R := R) (ρ := ρ) (δ := δ) (C := C)
        (C₃ := C₃) (c₀ := c₀) (Cxy := Cxy)
        hρ hρ_pos hρ_lt hδ_pos hδ_lt hC₃ hc₀ hCxy
        (le_refl C) hCxy_bound F G hF hG hcontrols

/--
Compact regularized-Borell constants give one replacement constant for all
Doob fibers when the local pointwise mixed-difference controls are available
with a common `C₃`.
-/
theorem exists_constant_longCodeDoobFiberReplacementStep_of_uniformPointwiseControls
    {q R : ℕ} [NeZero q] {ρ δ C₃ : ℝ}
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (hρ_pos : 0 < ρ)
    (hρ_lt : ρ < 1)
    (hδ_pos : 0 < δ)
    (hδ_lt : δ < 1 / 2)
    (hC₃ : 0 ≤ C₃)
    (F G : LongCodeRealFunc q R)
    (hF : ∀ x : LongCodePoint q R, F x ∈ Set.Icc (0 : ℝ) 1)
    (hG : ∀ y : LongCodePoint q R, G y ∈ Set.Icc (0 : ℝ) 1)
    (hcontrols :
      ∀ k : ℕ, k < R →
        ∀ xy : LongCodePoint q R × LongCodePoint q R,
          RegularizedBorellLocalPointwiseControls ρ δ C₃
            (longCodeDoobFiberBase (q := q) (R := R) k F xy.1)
            (longCodeDoobFiberBase (q := q) (R := R) k G xy.2)) :
    ∃ C : ℝ, 0 ≤ C ∧ LongCodeDoobFiberReplacementStep ρ δ C hρ F G := by
  have hρ_abs : |ρ| < 1 := by
    rw [abs_of_pos hρ_pos]
    exact hρ_lt
  rcases exists_borellJRegularized_globalStrongConcavityConstant
      hρ_abs hρ_pos hδ_pos hδ_lt with
    ⟨c₀, hc₀, hJxx_upper, hJyy_upper⟩
  rcases exists_borellJRegularizedMixedXY_upperBound
      (ρ := ρ) (δ := δ) hδ_pos hδ_lt with
    ⟨Cxy, hCxy, hCxy_bound⟩
  let C : ℝ := oneCoordinateReplacementConstant C₃ (q : ℝ) c₀ (Cxy * ρ)
  refine ⟨C, ?_, ?_⟩
  · exact oneCoordinateReplacementConstant_nonneg hC₃ (by exact_mod_cast Nat.zero_le q)
  · exact
      longCodeDoobFiberReplacementStep_of_uniformBorellPointwiseControls
        (q := q) (R := R) (ρ := ρ) (δ := δ) (C := C)
        (C₃ := C₃) (c₀ := c₀) (Cxy := Cxy)
        hρ hρ_pos hρ_lt hδ_pos hδ_lt hc₀ hCxy
        (le_refl C) hCxy_bound hJxx_upper hJyy_upper
        F G hF hG hcontrols

end

end UniqueGames.ConstantRegime
