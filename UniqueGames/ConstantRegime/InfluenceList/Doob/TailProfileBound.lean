import UniqueGames.ConstantRegime.InfluenceList.Doob.BorellPipeline

/-!
# UniqueGames.ConstantRegime.InfluenceList.Doob.TailProfileBound

This file contains the final finite tensor bookkeeping around the concrete
Doob/Lindeberg error sum.  It has two roles:

* uniformize the constants in the one-coordinate regularized-Borell Doob step;
* convert a coordinatewise domination of the concrete Doob error by variance
  profiles into the Rao/MOO tail-profile budget.
-/

namespace UniqueGames.ConstantRegime
open Gaussian Probability

open scoped BigOperators

noncomputable section

/--
Pointwise comparison between the common-influence scale and the mixed square-root
scale.  This is the algebraic step used before averaging conditional fiber
errors.
-/
theorem commonInfluenceError_le_mixedSqrt
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    commonInfluenceError α β ≤ α * Real.sqrt β + Real.sqrt α * β := by
  have hmin_le_left : min α β ≤ α := min_le_left α β
  have hmin_le_right : min α β ≤ β := min_le_right α β
  have hsqrt_left :
      Real.sqrt (min α β) ≤ Real.sqrt α :=
    Real.sqrt_le_sqrt hmin_le_left
  have hsqrt_right :
      Real.sqrt (min α β) ≤ Real.sqrt β :=
    Real.sqrt_le_sqrt hmin_le_right
  unfold commonInfluenceError
  calc
    Real.sqrt (min α β) * (α + β)
        = α * Real.sqrt (min α β) + β * Real.sqrt (min α β) := by ring
    _ ≤ α * Real.sqrt β + β * Real.sqrt α :=
        add_le_add
          (mul_le_mul_of_nonneg_left hsqrt_right hα)
          (mul_le_mul_of_nonneg_left hsqrt_left hβ)
    _ = α * Real.sqrt β + Real.sqrt α * β := by ring

theorem sqrt_le_sqrtH_mul_of_secondMoment_le
    {s H α : ℝ}
    (hH : 0 ≤ H) (hα : 0 ≤ α)
    (hs : s ≤ H * α ^ (2 : ℕ)) :
    Real.sqrt s ≤ Real.sqrt H * α := by
  calc
    Real.sqrt s ≤ Real.sqrt (H * α ^ (2 : ℕ)) :=
      Real.sqrt_le_sqrt hs
    _ = Real.sqrt H * α := by
      rw [Real.sqrt_mul hH (α ^ (2 : ℕ))]
      rw [Real.sqrt_sq_eq_abs, abs_of_nonneg hα]

section
open Probability.FiniteProbabilityMass

theorem _root_.Probability.FiniteProbabilityMass.secondMoment_sqrt_eq_avg
    {Ω : Type*} [Fintype Ω]
    (prob : Probability.FiniteProbabilityMass Ω)
    {a : Ω → ℝ} (ha_nonneg : ∀ ω : Ω, 0 ≤ a ω) :
    prob.secondMoment (fun ω : Ω => Real.sqrt (a ω)) = prob.avg a := by
  unfold secondMoment Probability.FiniteProbabilityMass.avg
  refine Finset.sum_congr rfl ?_
  intro ω _hω
  calc
    prob.weight ω * (fun ω : Ω => Real.sqrt (a ω)) ω ^ (2 : ℕ)
        = prob.weight ω * (Real.sqrt (a ω)) ^ (2 : ℕ) := rfl
    _ = prob.weight ω * a ω := by
        rw [Real.sq_sqrt (ha_nonneg ω)]

/--
Average conditional common-influence errors can be scalarized once the
conditional variance profiles have an `L²/L¹` bound.

This is the finite analytic bridge behind Rao's tensorized Doob step: the
fiberwise error is averaged first, then converted to the scalar martingale
variance profile.  The eventual hypercontractive input should provide the two
second-moment hypotheses for the actual long-code variance fibers.
-/
theorem _root_.Probability.FiniteProbabilityMass.avg_commonInfluenceError_le_two_sqrtH_commonInfluenceError
    {Ω : Type*} [Fintype Ω]
    (prob : Probability.FiniteProbabilityMass Ω)
    (a b : Ω → ℝ) {α β H : ℝ}
    (hH : 0 ≤ H)
    (ha_nonneg : ∀ ω : Ω, 0 ≤ a ω)
    (hb_nonneg : ∀ ω : Ω, 0 ≤ b ω)
    (ha_avg : prob.avg a = α)
    (hb_avg : prob.avg b = β)
    (ha2 : prob.secondMoment a ≤ H * α ^ (2 : ℕ))
    (hb2 : prob.secondMoment b ≤ H * β ^ (2 : ℕ)) :
    prob.avg (fun ω : Ω => commonInfluenceError (a ω) (b ω))
      ≤ (2 * Real.sqrt H) * commonInfluenceError α β := by
  have hα : 0 ≤ α := by
    rw [← ha_avg]
    exact prob.avg_nonneg ha_nonneg
  have hβ : 0 ≤ β := by
    rw [← hb_avg]
    exact prob.avg_nonneg hb_nonneg
  have hsqrtH_nonneg : 0 ≤ Real.sqrt H := Real.sqrt_nonneg H
  have hpoint :
      ∀ ω : Ω,
        commonInfluenceError (a ω) (b ω)
          ≤ a ω * Real.sqrt (b ω) + Real.sqrt (a ω) * b ω := by
    intro ω
    exact commonInfluenceError_le_mixedSqrt (ha_nonneg ω) (hb_nonneg ω)
  have havg_point :
      prob.avg (fun ω : Ω => commonInfluenceError (a ω) (b ω))
        ≤
      prob.avg (fun ω : Ω =>
        a ω * Real.sqrt (b ω) + Real.sqrt (a ω) * b ω) :=
    prob.avg_le_of_pointwise hpoint
  have hb_sqrt_second :
      prob.secondMoment (fun ω : Ω => Real.sqrt (b ω)) = β := by
    rw [prob.secondMoment_sqrt_eq_avg hb_nonneg, hb_avg]
  have ha_sqrt_second :
      prob.secondMoment (fun ω : Ω => Real.sqrt (a ω)) = α := by
    rw [prob.secondMoment_sqrt_eq_avg ha_nonneg, ha_avg]
  have hsqrt_a_second :
      Real.sqrt (prob.secondMoment a) ≤ Real.sqrt H * α :=
    sqrt_le_sqrtH_mul_of_secondMoment_le hH hα
      ha2
  have hsqrt_b_second :
      Real.sqrt (prob.secondMoment b) ≤ Real.sqrt H * β :=
    sqrt_le_sqrtH_mul_of_secondMoment_le hH hβ
      hb2
  have hterm_left :
      prob.avg (fun ω : Ω => a ω * Real.sqrt (b ω))
        ≤ (Real.sqrt H * α) * Real.sqrt β := by
    have hcs :=
      prob.avg_mul_le_sqrt_secondMoment_mul_sqrt_secondMoment
        a (fun ω : Ω => Real.sqrt (b ω))
    rw [hb_sqrt_second] at hcs
    exact hcs.trans
      (mul_le_mul_of_nonneg_right hsqrt_a_second (Real.sqrt_nonneg β))
  have hterm_right :
      prob.avg (fun ω : Ω => Real.sqrt (a ω) * b ω)
        ≤ Real.sqrt α * (Real.sqrt H * β) := by
    have hcs :=
      prob.avg_mul_le_sqrt_secondMoment_mul_sqrt_secondMoment
        (fun ω : Ω => Real.sqrt (a ω)) b
    rw [ha_sqrt_second] at hcs
    exact hcs.trans
      (mul_le_mul_of_nonneg_left hsqrt_b_second (Real.sqrt_nonneg α))
  have hmixed_avg :
      prob.avg (fun ω : Ω => commonInfluenceError (a ω) (b ω))
        ≤ Real.sqrt H * mixedMomentError α β := by
    calc
      prob.avg (fun ω : Ω => commonInfluenceError (a ω) (b ω))
          ≤
        prob.avg (fun ω : Ω =>
          a ω * Real.sqrt (b ω) + Real.sqrt (a ω) * b ω) := havg_point
      _ =
        prob.avg (fun ω : Ω => a ω * Real.sqrt (b ω)) +
          prob.avg (fun ω : Ω => Real.sqrt (a ω) * b ω) := by
          rw [prob.avg_add]
      _ ≤
        (Real.sqrt H * α) * Real.sqrt β +
          Real.sqrt α * (Real.sqrt H * β) := by
          exact add_le_add hterm_left hterm_right
      _ = Real.sqrt H * mixedMomentError α β := by
          unfold mixedMomentError
          ring
  have hmixed :
      Real.sqrt H * mixedMomentError α β
        ≤ Real.sqrt H * (2 * commonInfluenceError α β) :=
    mul_le_mul_of_nonneg_left
      (mixedMomentError_le_two_commonInfluenceError hα hβ)
      hsqrtH_nonneg
  calc
    prob.avg (fun ω : Ω => commonInfluenceError (a ω) (b ω))
        ≤ Real.sqrt H * mixedMomentError α β := hmixed_avg
    _ ≤ Real.sqrt H * (2 * commonInfluenceError α β) := hmixed
    _ = (2 * Real.sqrt H) * commonInfluenceError α β := by ring

end

/--
Uniform one-coordinate Doob replacement from global regularized-Borell
constants and local Taylor/mixed controls.

The point of this theorem is that `c₀`, `Cxy`, and the final replacement
constant `C` are chosen once for all fibers.  The hypotheses are exactly the
global compact controls produced by the regularized Borell API, plus the local
third-derivative/mixed-partial controls at the Doob base point.
-/
theorem longCodeDoobFiberReplacementStep_of_uniformBorellControls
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
          RegularizedBorellLocalXControls ρ δ C₃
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
      mass.pairOneCoordinateReplacement_le_of_maxCorr_IccTaylorSecondDeriv_xMixedPartial_fourthMoment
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
        hA4 hB4
        (hcontrols k hk xy).xTaylor
        (hcontrols k hk xy).yTaylor
        (fun z hz => hJxx_upper z y₀ hz hy_mem)
        (fun z hz => hJyy_upper x₀ z hx_mem hz)
        hx_mem hy_mem hA_range hB_range
        (hcontrols k hk xy).mixed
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
Compactness of the regularized Borell square supplies one global replacement
constant for all Doob fibers, once the third-derivative/mixed local controls
are available with a common `C₃`.
-/
theorem exists_constant_longCodeDoobFiberReplacementStep_of_uniformLocalControls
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
          RegularizedBorellLocalXControls ρ δ C₃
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
      longCodeDoobFiberReplacementStep_of_uniformBorellControls
        (q := q) (R := R) (ρ := ρ) (δ := δ) (C := C)
        (C₃ := C₃) (c₀ := c₀) (Cxy := Cxy)
        hρ hρ_pos hρ_lt hδ_pos hδ_lt hc₀ hCxy
        (le_refl C) hCxy_bound hJxx_upper hJyy_upper
        F G hF hG hcontrols

/--
The concrete Doob fiber-error sum is bounded by the Rao/MOO tail-profile budget
once each coordinate's concrete averaged error is dominated by the scalar
variance-profile step error.
-/
theorem longCodeDoobFiberErrorSum_le_tailProfileBudget_of_stepError
    {q R : ℕ} [NeZero q] {ρ C τ Rtail : ℝ} {hρ : 0 ≤ ρ ∧ ρ ≤ 1}
    {F G : LongCodeRealFunc q R} {α β tail : ℕ → ℝ}
    (hC : 0 ≤ C)
    (hprofile : TailProfileVarianceContext R α β tail τ Rtail)
    (hstep :
      ∀ k : ℕ, k < R →
        longCodeDoobFiberAveragedErrorOfNat
          (q := q) (R := R) ρ hρ C F G k
          ≤ C * commonInfluenceStepError α β k) :
    longCodeDoobFiberErrorSum (q := q) (R := R) ρ hρ C F G
      ≤ C * (2 * Real.sqrt τ + 2 * Real.sqrt Rtail) := by
  have hsum :
      (Finset.range R).sum
          (fun k =>
            longCodeDoobFiberAveragedErrorOfNat
              (q := q) (R := R) ρ hρ C F G k)
        ≤
      (Finset.range R).sum
          (fun k => C * commonInfluenceStepError α β k) := by
    refine Finset.sum_le_sum ?_
    intro k hk
    exact hstep k (by simpa using hk)
  have htail :
      (Finset.range R).sum (fun k => commonInfluenceStepError α β k)
        ≤ 2 * Real.sqrt τ + 2 * Real.sqrt Rtail :=
    sum_commonInfluenceStepError_le_two_sqrt_add_two_sqrt_tailProfile
      hprofile
  have htailC :
      (Finset.range R).sum (fun k => C * commonInfluenceStepError α β k)
        ≤ C * (2 * Real.sqrt τ + 2 * Real.sqrt Rtail) := by
    calc
      (Finset.range R).sum (fun k => C * commonInfluenceStepError α β k)
          =
        C * (Finset.range R).sum
          (fun k => commonInfluenceStepError α β k) := by
        rw [Finset.mul_sum]
      _ ≤ C * (2 * Real.sqrt τ + 2 * Real.sqrt Rtail) :=
        mul_le_mul_of_nonneg_left htail hC
  exact hsum.trans htailC

/--
Low-degree no-common plus endpoint tail profiles bound the concrete Doob
fiber-error sum, provided the concrete coordinate errors have been scalarized
against the endpoint variance profiles.
-/
theorem longCodeDoobFiberErrorSum_le_lowDegreeTailProfileBudget_of_stepError
    {q R : ℕ} [NeZero q] {ρ C τ Rtail : ℝ} {hρ : 0 ≤ ρ ∧ ρ ≤ 1}
    {F G : LongCodeRealFunc q R}
    {α β lowα lowβ tailα tailβ : ℕ → ℝ}
    (hC : 0 ≤ C)
    (hprofile :
      LowDegreeTailProfileContext R α β lowα lowβ tailα tailβ τ Rtail)
    (hstep :
      ∀ k : ℕ, k < R →
        longCodeDoobFiberAveragedErrorOfNat
          (q := q) (R := R) ρ hρ C F G k
          ≤ C * commonInfluenceStepError α β k) :
    longCodeDoobFiberErrorSum (q := q) (R := R) ρ hρ C F G
      ≤ C * (2 * Real.sqrt τ + 2 * Real.sqrt Rtail) :=
  longCodeDoobFiberErrorSum_le_tailProfileBudget_of_stepError
    (q := q) (R := R) (ρ := ρ) (C := C) (τ := τ)
    (Rtail := Rtail) (hρ := hρ) (F := F) (G := G)
    hC (tailProfileVarianceContext_of_lowDegreeTailProfile hprofile) hstep

/-- Left endpoint conditional variance, viewed on the correlated pair space. -/
abbrev longCodeDoobLeftFiberVarianceOnPair
    {q R : ℕ} [NeZero q] (k : ℕ) (hk : k < R)
    (F : LongCodeRealFunc q R)
    (xy : LongCodePoint q R × LongCodePoint q R) : ℝ :=
  longCodeDoobFiberVariance (q := q) (R := R) k hk F xy.1

/-- Right endpoint conditional variance, viewed on the correlated pair space. -/
abbrev longCodeDoobRightFiberVarianceOnPair
    {q R : ℕ} [NeZero q] (k : ℕ) (hk : k < R)
    (G : LongCodeRealFunc q R)
    (xy : LongCodePoint q R × LongCodePoint q R) : ℝ :=
  longCodeDoobFiberVariance (q := q) (R := R) k hk G xy.2

/-- Scalar martingale variance profile obtained by averaging left fiber variances. -/
abbrev longCodeDoobLeftFiberVarianceAvg
    {q R : ℕ} [NeZero q] (ρ : ℝ) (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (k : ℕ) (hk : k < R) (F : LongCodeRealFunc q R) : ℝ :=
  (longCodeNoisePairMass (q := q) (R := R) ρ hρ).avg
    (longCodeDoobLeftFiberVarianceOnPair (q := q) (R := R) k hk F)

/-- Scalar martingale variance profile obtained by averaging right fiber variances. -/
abbrev longCodeDoobRightFiberVarianceAvg
    {q R : ℕ} [NeZero q] (ρ : ℝ) (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (k : ℕ) (hk : k < R) (G : LongCodeRealFunc q R) : ℝ :=
  (longCodeNoisePairMass (q := q) (R := R) ρ hρ).avg
    (longCodeDoobRightFiberVarianceOnPair (q := q) (R := R) k hk G)

/-- `L²` size of the left conditional-variance profile on the pair space. -/
def longCodeDoobLeftFiberVarianceSecondMoment
    {q R : ℕ} [NeZero q] (ρ : ℝ) (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (k : ℕ) (hk : k < R) (F : LongCodeRealFunc q R) : ℝ :=
  (longCodeNoisePairMass (q := q) (R := R) ρ hρ).secondMoment
    (longCodeDoobLeftFiberVarianceOnPair (q := q) (R := R) k hk F)

/-- `L²` size of the right conditional-variance profile on the pair space. -/
def longCodeDoobRightFiberVarianceSecondMoment
    {q R : ℕ} [NeZero q] (ρ : ℝ) (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (k : ℕ) (hk : k < R) (G : LongCodeRealFunc q R) : ℝ :=
  (longCodeNoisePairMass (q := q) (R := R) ρ hρ).secondMoment
    (longCodeDoobRightFiberVarianceOnPair (q := q) (R := R) k hk G)

/--
Concrete averaged Doob fiber error scalarized by an `L²/L¹` bound for the
conditional variance profiles.
-/
theorem longCodeDoobFiberAveragedErrorOfNat_le_of_varianceSecondMomentProfile
    {q R : ℕ} [NeZero q] {ρ C H : ℝ} {hρ : 0 ≤ ρ ∧ ρ ≤ 1}
    {F G : LongCodeRealFunc q R} {α β : ℕ → ℝ}
    (hC : 0 ≤ C) (hH : 0 ≤ H)
    (k : ℕ) (hk : k < R)
    (hα_avg :
      longCodeDoobLeftFiberVarianceAvg
        (q := q) (R := R) ρ hρ k hk F = α k)
    (hβ_avg :
      longCodeDoobRightFiberVarianceAvg
        (q := q) (R := R) ρ hρ k hk G = β k)
    (hα_l2 :
      longCodeDoobLeftFiberVarianceSecondMoment
        (q := q) (R := R) ρ hρ k hk F ≤ H * (α k) ^ (2 : ℕ))
    (hβ_l2 :
      longCodeDoobRightFiberVarianceSecondMoment
        (q := q) (R := R) ρ hρ k hk G ≤ H * (β k) ^ (2 : ℕ)) :
    longCodeDoobFiberAveragedErrorOfNat
        (q := q) (R := R) ρ hρ C F G k
      ≤
    (C * (2 * Real.sqrt H)) * commonInfluenceStepError α β k := by
  let prob := longCodeNoisePairMass (q := q) (R := R) ρ hρ
  let a :=
    longCodeDoobLeftFiberVarianceOnPair
      (q := q) (R := R) k hk F
  let b :=
    longCodeDoobRightFiberVarianceOnPair
      (q := q) (R := R) k hk G
  have ha_nonneg :
      ∀ xy : LongCodePoint q R × LongCodePoint q R, 0 ≤ a xy := by
    intro xy
    exact Probability.avg_nonneg fun u : LongCodeValue q =>
      sq_nonneg (longCodeDoobFiberIncrement (q := q) (R := R) k hk F xy.1 u)
  have hb_nonneg :
      ∀ xy : LongCodePoint q R × LongCodePoint q R, 0 ≤ b xy := by
    intro xy
    exact Probability.avg_nonneg fun u : LongCodeValue q =>
      sq_nonneg (longCodeDoobFiberIncrement (q := q) (R := R) k hk G xy.2 u)
  have hscalar :
      prob.avg (fun xy : LongCodePoint q R × LongCodePoint q R =>
          commonInfluenceError (a xy) (b xy))
        ≤ (2 * Real.sqrt H) * commonInfluenceError (α k) (β k) := by
    exact
      prob.avg_commonInfluenceError_le_two_sqrtH_commonInfluenceError
        a b hH ha_nonneg hb_nonneg
        (by simpa [longCodeDoobLeftFiberVarianceAvg, prob, a] using hα_avg)
        (by simpa [longCodeDoobRightFiberVarianceAvg, prob, b] using hβ_avg)
        (by simpa [longCodeDoobLeftFiberVarianceSecondMoment, prob, a] using hα_l2)
        (by simpa [longCodeDoobRightFiberVarianceSecondMoment, prob, b] using hβ_l2)
  have havg_mul :
      longCodeDoobFiberAveragedErrorOfNat
          (q := q) (R := R) ρ hρ C F G k
        =
      C * prob.avg (fun xy : LongCodePoint q R × LongCodePoint q R =>
          commonInfluenceError (a xy) (b xy)) := by
    simp [longCodeDoobFiberAveragedErrorOfNat, hk,
      longCodeDoobFiberAveragedError, longCodeDoobFiberCommonInfluenceError,
      prob, a, b, longCodeDoobLeftFiberVarianceOnPair,
      longCodeDoobRightFiberVarianceOnPair, FiniteProbabilityMass.avg,
      Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro xy _hxy
    ring
  calc
    longCodeDoobFiberAveragedErrorOfNat
        (q := q) (R := R) ρ hρ C F G k
        =
      C * prob.avg (fun xy : LongCodePoint q R × LongCodePoint q R =>
        commonInfluenceError (a xy) (b xy)) := havg_mul
    _ ≤ C * ((2 * Real.sqrt H) * commonInfluenceError (α k) (β k)) :=
      mul_le_mul_of_nonneg_left hscalar hC
    _ = (C * (2 * Real.sqrt H)) * commonInfluenceStepError α β k := by
      simp [commonInfluenceStepError, commonInfluenceError]
      ring

/--
Concrete Doob fiber-error sum bounded from low-degree no-common/tail data,
assuming the conditional variance profiles satisfy the scalar `L²/L¹`
hypercontractive bound coordinatewise.
-/
theorem longCodeDoobFiberErrorSum_le_lowDegreeTailProfileBudget_of_varianceSecondMoment
    {q R : ℕ} [NeZero q] {ρ C H τ Rtail : ℝ} {hρ : 0 ≤ ρ ∧ ρ ≤ 1}
    {F G : LongCodeRealFunc q R}
    {α β lowα lowβ tailα tailβ : ℕ → ℝ}
    (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hprofile :
      LowDegreeTailProfileContext R α β lowα lowβ tailα tailβ τ Rtail)
    (hα_avg :
      ∀ k : ℕ, ∀ hk : k < R,
        longCodeDoobLeftFiberVarianceAvg
          (q := q) (R := R) ρ hρ k hk F = α k)
    (hβ_avg :
      ∀ k : ℕ, ∀ hk : k < R,
        longCodeDoobRightFiberVarianceAvg
          (q := q) (R := R) ρ hρ k hk G = β k)
    (hα_l2 :
      ∀ k : ℕ, ∀ hk : k < R,
        longCodeDoobLeftFiberVarianceSecondMoment
          (q := q) (R := R) ρ hρ k hk F ≤ H * (α k) ^ (2 : ℕ))
    (hβ_l2 :
      ∀ k : ℕ, ∀ hk : k < R,
        longCodeDoobRightFiberVarianceSecondMoment
          (q := q) (R := R) ρ hρ k hk G ≤ H * (β k) ^ (2 : ℕ)) :
    longCodeDoobFiberErrorSum (q := q) (R := R) ρ hρ C F G
      ≤
    (C * (2 * Real.sqrt H)) *
      (2 * Real.sqrt τ + 2 * Real.sqrt Rtail) := by
  let Ceff : ℝ := C * (2 * Real.sqrt H)
  have hCeff : 0 ≤ Ceff := by
    exact mul_nonneg hC (mul_nonneg (by norm_num) (Real.sqrt_nonneg H))
  have hsum :
      (Finset.range R).sum
          (fun k =>
            longCodeDoobFiberAveragedErrorOfNat
              (q := q) (R := R) ρ hρ C F G k)
        ≤
      (Finset.range R).sum
          (fun k => Ceff * commonInfluenceStepError α β k) := by
    refine Finset.sum_le_sum ?_
    intro k hk_mem
    have hk : k < R := by simpa using hk_mem
    simpa [Ceff] using
      longCodeDoobFiberAveragedErrorOfNat_le_of_varianceSecondMomentProfile
        (q := q) (R := R) (ρ := ρ) (C := C) (H := H)
        (hρ := hρ) (F := F) (G := G) (α := α) (β := β)
        hC hH k hk (hα_avg k hk) (hβ_avg k hk)
        (hα_l2 k hk) (hβ_l2 k hk)
  have htail :
      (Finset.range R).sum (fun k => commonInfluenceStepError α β k)
        ≤ 2 * Real.sqrt τ + 2 * Real.sqrt Rtail :=
    sum_commonInfluenceStepError_le_two_sqrt_add_two_sqrt_tailProfile
      (tailProfileVarianceContext_of_lowDegreeTailProfile hprofile)
  have htailC :
      (Finset.range R).sum (fun k => Ceff * commonInfluenceStepError α β k)
        ≤ Ceff * (2 * Real.sqrt τ + 2 * Real.sqrt Rtail) := by
    calc
      (Finset.range R).sum (fun k => Ceff * commonInfluenceStepError α β k)
          =
        Ceff * (Finset.range R).sum
          (fun k => commonInfluenceStepError α β k) := by
        rw [Finset.mul_sum]
      _ ≤ Ceff * (2 * Real.sqrt τ + 2 * Real.sqrt Rtail) :=
        mul_le_mul_of_nonneg_left htail hCeff
  exact hsum.trans htailC

/--
Smoothed transported one-edge product bound after the concrete Doob fiber-error
sum has been controlled by the low-degree no-common/tail-profile budget.
-/
theorem longCodeInner_le_borellJ_means_add_of_smoothedDoobFiberReplacement_lowDegreeTailProfile
    {q R : ℕ} [NeZero q]
    {rho rhoPrime lam δ C τ Rtail ε : ℝ}
    {α β lowα lowβ tailα tailβ : ℕ → ℝ}
    (hrho : rho = rhoPrime * lam ^ (2 : ℕ))
    (hrhoPrime : 0 ≤ rhoPrime ∧ rhoPrime ≤ 1)
    (hrhoPrimeMem : 0 < rhoPrime ∧ rhoPrime < 1)
    (hlam : 0 ≤ lam ∧ lam ≤ 1)
    (hδ : 0 ≤ δ ∧ δ ≤ 1 / 2)
    (hC : 0 ≤ C)
    (π : Equiv.Perm (Fin R))
    (f g : LongCodeRealFunc q R)
    (hf0 : ∀ x : LongCodePoint q R, 0 ≤ f x)
    (hf1 : ∀ x : LongCodePoint q R, f x ≤ 1)
    (hg0 : ∀ x : LongCodePoint q R, 0 ≤ g x)
    (hg1 : ∀ x : LongCodePoint q R, g x ≤ 1)
    (hfiber :
      LongCodeDoobFiberReplacementStep rhoPrime δ C hrhoPrime
        (longCodeNoise (q := q) (R := R) lam f)
        (longCodeNoise (q := q) (R := R) lam
          (longCodePermuteRealFunc (q := q) (R := R) π g)))
    (hprofile :
      LowDegreeTailProfileContext R α β lowα lowβ tailα tailβ τ Rtail)
    (hstep :
      ∀ k : ℕ, k < R →
        longCodeDoobFiberAveragedErrorOfNat
          (q := q) (R := R) rhoPrime hrhoPrime C
          (longCodeNoise (q := q) (R := R) lam f)
          (longCodeNoise (q := q) (R := R) lam
            (longCodePermuteRealFunc (q := q) (R := R) π g)) k
          ≤ C * commonInfluenceStepError α β k)
    (hmod :
      ∀ x' y',
        (0 ≤ x' ∧ x' ≤ 1) →
        (0 ≤ y' ∧ y' ≤ 1) →
        |x' - longCodeMean f| ≤ δ →
        |y' - longCodeMean g| ≤ δ →
        |borellJ x' y' rhoPrime -
            borellJ (longCodeMean f) (longCodeMean g) rhoPrime| ≤ ε) :
    longCodeInner (q := q) (R := R) f
        (longCodeNoise (q := q) (R := R) rho
          (longCodePermuteRealFunc (q := q) (R := R) π g))
      ≤
    borellJ (longCodeMean f) (longCodeMean g) rhoPrime +
      C * (2 * Real.sqrt τ + 2 * Real.sqrt Rtail) + (3 * δ + ε) := by
  have hmain :=
    longCodeInner_le_borellJ_means_add_of_smoothedDoobFiberReplacement
      (q := q) (R := R) (rho := rho) (rhoPrime := rhoPrime)
      (lam := lam) (δ := δ) (C := C) (ε := ε)
      hrho hrhoPrime hrhoPrimeMem hlam hδ π f g
      hf0 hf1 hg0 hg1 hfiber hmod
  have hsum :
      longCodeDoobFiberErrorSum (q := q) (R := R) rhoPrime hrhoPrime C
        (longCodeNoise (q := q) (R := R) lam f)
        (longCodeNoise (q := q) (R := R) lam
          (longCodePermuteRealFunc (q := q) (R := R) π g))
        ≤ C * (2 * Real.sqrt τ + 2 * Real.sqrt Rtail) :=
    longCodeDoobFiberErrorSum_le_lowDegreeTailProfileBudget_of_stepError
      (q := q) (R := R) (ρ := rhoPrime) (C := C)
      (τ := τ) (Rtail := Rtail) (hρ := hrhoPrime)
      (F := longCodeNoise (q := q) (R := R) lam f)
      (G := longCodeNoise (q := q) (R := R) lam
        (longCodePermuteRealFunc (q := q) (R := R) π g))
      hC hprofile hstep
  linarith

end

end UniqueGames.ConstantRegime
