import PCP.MRLowDegree.DimensionInduction.Pointwise.SelectionScale

/-!
# Fixed-core pointwise variance budget

This module shows that the fixed-core pointwise variance budget
`mrLemma9PointwiseVarianceFieldBudget` of the proof of Lemma 9.1 of Moshkovitz–Raz,
*Sub-constant error low degree test of almost-linear size*, does not follow from the Section 6
margin estimates.

The pointwise selection chooses

* `eps = theta / 2`, because the pointwise coverage budget leaves one theta of
  Claim 2 slack for the two Lemma 6.3 sampler deviations;
* `eta = theta^2 / 8`, so that the list-union/deviation condition
  `(2 / theta) * eta < eps` holds with room to spare.

With Chebyshev in `PlowDimFixedCorePointwiseSelectionContracts`, the variance
must fit under `eta * eps^2 = theta^4 / 32`. The fixed-core variance estimate
`1 / |K| + plowDimSection6FixedCoreDegenerateLoss` only satisfies a quadratic budget at the
theta scale. Indeed the `1 / |K|` term is
itself quadratic in theta: the eighth-root subfield summand
dominates `sqrt (1 / |K|)` on the range `1 / |K| ≤ 1`.

Consequently `mrLemma9PointwiseVarianceFieldBudget` is not a
consequence of the theta and degenerate-margin estimates when theta is small. The quartic
bound comes from a stronger pointwise sampler variance
estimate, which `PCP.MRLowDegree.DimensionInduction.Pointwise.QuarticSampler` proves in
the patched close regime.

The quartic field side condition used for Lemma 10.2 is on the
larger Theorem 21 epsilon scale and does not by itself imply the small
`theta^4 / 32` budget.
-/

namespace PCP.MRLowDegree
section

noncomputable section

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ]
variable {m d0 : ℕ}

omit [Field F] [Algebra K F] [DecidableEq F] [Fintype Fˣ] in
/--
The exact variance capacity created by the pointwise selection parameters:
`eta * eps^2 = theta^4 / 32`.
-/
theorem mrLemma9PointwiseSelection_varianceCapacity_eq_theta_four_div
    (K F : Type*) [Fintype K] [Fintype F] (m d0 : ℕ) :
    mrLemma9PointwiseSelectionEta K F m d0 *
        (mrLemma9PointwiseSelectionEps K F m d0) ^ (2 : ℕ) =
      (mrLemma9DimensionTheta K F m d0) ^ (4 : ℕ) / 32 := by
  unfold mrLemma9PointwiseSelectionEta mrLemma9PointwiseSelectionEps
  ring

omit [Field F] [Algebra K F] [DecidableEq F] [Fintype Fˣ] in
/--
The variance budget `mrLemma9PointwiseVarianceFieldBudget` is exactly the inequality
`1 / |K| + plowDimSection6FixedCoreDegenerateLoss ≤ theta^4 / 32`.
-/
theorem mrLemma9PointwiseVarianceFieldBudget_iff_theta_four
    (K F : Type*) [Fintype K] [Fintype F] (m d0 : ℕ) :
    mrLemma9PointwiseVarianceFieldBudget K F m d0 ↔
      1 / (Fintype.card K : ℝ) + plowDimSection6FixedCoreDegenerateLoss K F m ≤
        (mrLemma9DimensionTheta K F m d0) ^ (4 : ℕ) / 32 := by
  unfold mrLemma9PointwiseVarianceFieldBudget
  rw [mrLemma9PointwiseSelection_varianceCapacity_eq_theta_four_div]

omit [Field F] [Algebra K F] [DecidableEq F] [Fintype Fˣ] in
/--
The `1 / |K|` part of the fixed-core pointwise variance is at most `theta^2 / 256`: it is
controlled quadratically, not quartically, by theta.
-/
theorem inv_card_le_mrLemma9DimensionTheta_sq_div
    (K F : Type*) [Fintype K] [Fintype F] (m d0 : ℕ) :
    1 / (Fintype.card K : ℝ) ≤
      (mrLemma9DimensionTheta K F m d0) ^ (2 : ℕ) / 256 := by
  let Kcard : ℝ := Fintype.card K
  let s : ℝ := Real.sqrt (1 / Kcard)
  let theta : ℝ := mrLemma9DimensionTheta K F m d0
  have hs_nonneg : 0 ≤ s := by
    dsimp [s]
    positivity
  have htheta_nonneg : 0 ≤ theta := by
    dsimp [theta]
    exact mrLemma9DimensionTheta_nonneg K F m d0
  have hKinv_nonneg : (0 : ℝ) ≤ 1 / (Fintype.card K : ℝ) := by
    positivity
  have hKinv_le_one : (1 : ℝ) / (Fintype.card K : ℝ) ≤ 1 := by
    by_cases hzero : Fintype.card K = 0
    · simp [hzero]
    · have hcard_pos_nat : 0 < Fintype.card K := Nat.pos_of_ne_zero hzero
      have hcard_pos : (0 : ℝ) < (Fintype.card K : ℝ) := by
        exact_mod_cast hcard_pos_nat
      have hcard_ge_one : (1 : ℝ) ≤ (Fintype.card K : ℝ) := by
        exact_mod_cast (Nat.succ_le_iff.mpr hcard_pos_nat)
      rw [div_le_one hcard_pos]
      exact hcard_ge_one
  have hs_le_eighth :
      s ≤ mrEighthRoot (1 / (Fintype.card K : ℝ)) := by
    dsimp [s, Kcard]
    exact (sqrt_le_mrFourthRoot_of_le_one hKinv_nonneg hKinv_le_one).trans
      (mrFourthRoot_le_mrEighthRoot_of_le_one hKinv_le_one)
  have hfield_nonneg :
      0 ≤ mrFourthRoot ((m : ℝ) * ((d0 : ℝ) / (Fintype.card F : ℝ))) :=
    mrFourthRoot_nonneg
  have hsubfield_nonneg : 0 ≤ mrEighthRoot (1 / (Fintype.card K : ℝ)) :=
    mrEighthRoot_nonneg
  have htheta_lower : 16 * s ≤ theta := by
    dsimp [theta, mrLemma9DimensionTheta, mrDimensionTheta]
    nlinarith [hs_le_eighth, hfield_nonneg, hsubfield_nonneg]
  have hs_sq : s ^ (2 : ℕ) = 1 / Kcard := by
    dsimp [s]
    rw [Real.sq_sqrt]
    positivity
  have hsquare :
      (16 * s) ^ (2 : ℕ) ≤ theta ^ (2 : ℕ) :=
    (sq_le_sq₀ (by positivity) htheta_nonneg).2 htheta_lower
  have hleft : (16 * s) ^ (2 : ℕ) = 256 * (1 / Kcard) := by
    rw [mul_pow, hs_sq]
    norm_num
  rw [hleft] at hsquare
  dsimp [theta, Kcard] at hsquare ⊢
  nlinarith

omit [DecidableEq F] [Fintype Fˣ] in
/--
What the Section 6 degenerate-margin estimate gives for the
fixed-core pointwise variance when `m ≥ 3`: the quadratic budget `(65/256) theta^2`, not the
quartic budget needed by `mrLemma9PointwiseVarianceFieldBudget`.
-/
theorem mrLemma9PointwiseVariance_quadraticBudget_of_three_le
    (hm : 3 ≤ m) :
    1 / (Fintype.card K : ℝ) + plowDimSection6FixedCoreDegenerateLoss K F m ≤
      (65 / 256 : ℝ) *
        (mrLemma9DimensionTheta K F m d0) ^ (2 : ℕ) := by
  let theta : ℝ := mrLemma9DimensionTheta K F m d0
  let degLoss : ℝ := plowDimSection6FixedCoreDegenerateLoss K F m
  have hinv :
      1 / (Fintype.card K : ℝ) ≤ theta ^ (2 : ℕ) / 256 := by
    dsimp [theta]
    exact inv_card_le_mrLemma9DimensionTheta_sq_div K F m d0
  have hbudget :
      plowDimSection6DegenerateMarginBudget K F m d0 :=
    plowDimSection6DegenerateMarginBudget_of_three_le
      (K := K) (F := F) (m := m) (d0 := d0) hm
  have hdeg : degLoss ≤ theta ^ (2 : ℕ) / 4 := by
    dsimp [plowDimSection6DegenerateMarginBudget, theta, degLoss] at hbudget
    nlinarith
  nlinarith

omit [DecidableEq F] [Fintype Fˣ] in
/--
The quartic variance budget follows from the
quadratic estimate when `theta^2 ≥ 65/8`, that is, only when theta is large. This is the
opposite of the small-error regime in which the budget is used, so the theorem only records the
limit of the quadratic estimate.
-/
theorem mrLemma9PointwiseVarianceFieldBudget_of_three_le_of_large_theta
    (hm : 3 ≤ m)
    (htheta_large :
      (65 / 8 : ℝ) ≤ (mrLemma9DimensionTheta K F m d0) ^ (2 : ℕ)) :
    mrLemma9PointwiseVarianceFieldBudget K F m d0 := by
  let theta : ℝ := mrLemma9DimensionTheta K F m d0
  have hquad :
      1 / (Fintype.card K : ℝ) + plowDimSection6FixedCoreDegenerateLoss K F m ≤
        (65 / 256 : ℝ) * theta ^ (2 : ℕ) := by
    dsimp [theta]
    exact
      mrLemma9PointwiseVariance_quadraticBudget_of_three_le
        (K := K) (F := F) (m := m) (d0 := d0) hm
  have htheta_sq_nonneg : 0 ≤ theta ^ (2 : ℕ) := by
    positivity
  have hquartic :
      (65 / 256 : ℝ) * theta ^ (2 : ℕ) ≤ theta ^ (4 : ℕ) / 32 := by
    have htheta_large' : (65 / 8 : ℝ) ≤ theta ^ (2 : ℕ) := by
      simpa [theta] using htheta_large
    nlinarith [htheta_sq_nonneg, htheta_large']
  rw [mrLemma9PointwiseVarianceFieldBudget_iff_theta_four]
  exact hquad.trans hquartic

end

end
end PCP.MRLowDegree
