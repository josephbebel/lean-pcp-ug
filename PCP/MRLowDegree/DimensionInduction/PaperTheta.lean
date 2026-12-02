import PCP.MRLowDegree.DimensionInduction.Theta
import PCP.MRLowDegree.Theorem21.Parameters

/-!
# The scale `θ_k` of Lemma 9.1

`PCP.MRLowDegree.DimensionInduction.Theta` proves the dimension-induction arithmetic
for the scale `mrDimensionTheta`. This module records the scale
under the Lemma 9.1 names of Moshkovitz–Raz (MR), *Sub-constant error low degree test of
almost-linear size*:

`θ_k = 2^4 * ((k d / |F|)^(1/4) + (1 / |K|)^(1/8))`.

The statements below are the arithmetic facts used by the two induction
steps and by the final bound:

* Claim 1(k) to Claim 2(k), via the residual list-decoding gap;
* Claim 2(k) to Claim 1(k+1), via monotonicity of `θ_k` in `k`;
* normalization of the full Claim 2 loss by the error scale `Δ` of Theorem 21.
-/

namespace PCP.MRLowDegree
section


noncomputable section

/--
The scale `θ_k = 16 ((k d / |F|)^(1/4) + (1 / |K|)^(1/8))` of Lemma 9.1 of MR.
-/
def mrLemma9DimensionTheta
    (K F : Type*) [Fintype K] [Fintype F] (k d : ℕ) : ℝ :=
  mrDimensionTheta K F k d

/--
The plane-density threshold `2(k-1)d/|F| + 1/|K|` of Lemma 9.1 of MR, used to prune the list
when Claim 1 is converted to Claim 2.
-/
def mrLemma9RestrictionThreshold
    (K F : Type*) [Fintype K] [Fintype F] (k d : ℕ) : ℝ :=
  2 * ((k - 1 : ℕ) : ℝ) * ((d : ℝ) / (Fintype.card F : ℝ)) +
    1 / (Fintype.card K : ℝ)

/-- The scale `θ_k` is nonnegative. -/
theorem mrLemma9DimensionTheta_nonneg
    (K F : Type*) [Fintype K] [Fintype F] (k d : ℕ) :
    0 ≤ mrLemma9DimensionTheta K F k d := by
  exact mrDimensionTheta_nonneg K F k d

/-- The scale `θ_k` is strictly positive over a finite field `K`. -/
theorem mrLemma9DimensionTheta_pos
    (K F : Type*) [Field K] [Fintype K] [Fintype F] (k d : ℕ) :
    0 < mrLemma9DimensionTheta K F k d := by
  exact mrDimensionTheta_pos K F k d

/--
The scale `θ_k` is monotone in the ambient dimension `k`.
-/
theorem mrLemma9DimensionTheta_le_succ
    (K F : Type*) [Fintype K] [Fintype F] (k d : ℕ) :
    mrLemma9DimensionTheta K F k d ≤
      mrLemma9DimensionTheta K F (k + 1) d := by
  exact mrDimensionTheta_le_succ K F k d

/--
When `θ_k ≤ 4`, the scale `θ_k` dominates the
interpolation/list-decoding epsilon `2 * sqrt(2 (k - 1) d / |F|)`.
-/
theorem two_mul_dimensionInductionEpsilon_le_mrLemma9DimensionTheta_of_le_four
    (K F : Type*) [Fintype K] [Fintype F] (k d : ℕ) :
    mrLemma9DimensionTheta K F k d ≤ 4 →
    2 * Real.sqrt (2 * ((k - 1 : ℕ) : ℝ) *
        ((d : ℝ) / (Fintype.card F : ℝ))) ≤
      mrLemma9DimensionTheta K F k d := by
  exact two_mul_dimensionInductionEpsilon_le_mrDimensionTheta_of_le_four K F k d

/--
The Claim 1(k) `→` Claim 2(k) gap inequality of Lemma 9.1, at the scale `θ_k`.
-/
theorem claimOne_to_claimTwo_mrLemma9Theta_gap_lower_bound_of_le_four
    (K F : Type*) [Fintype K] [Fintype F] (k d : ℕ) :
    mrLemma9DimensionTheta K F k d ≤ 4 →
    let theta := mrLemma9DimensionTheta K F k d
    let eps0 := Real.sqrt (2 * ((k - 1 : ℕ) : ℝ) *
      ((d : ℝ) / (Fintype.card F : ℝ)))
    theta ≤ (((8 * (k : ℝ) - 14) * theta - eps0) -
        (8 * (k : ℝ) - 16) * theta) - eps0 := by
  intro htheta_le_four theta eps0
  exact claimOne_to_claimTwo_gap_lower_bound k
    (two_mul_dimensionInductionEpsilon_le_mrLemma9DimensionTheta_of_le_four
      K F k d htheta_le_four)

/--
Small fourth-root arithmetic used in Lemma 9.1: if the `kd/|F|` fourth-root
term is below `1/16` and `theta` contains the corresponding `64u` summand,
then the square-root-sized field budget is below `theta²/4`.
-/
theorem two_mul_pow_four_le_quarter_sq_of_le_sixteenth
    {u theta : ℝ} (hu_nonneg : 0 ≤ u) (hu_le : u ≤ 1 / 16)
    (htheta_lower : 64 * u ≤ theta) :
    2 * u ^ (4 : ℕ) ≤ theta ^ (2 : ℕ) / 4 := by
  have htheta_nonneg : 0 ≤ theta := by
    nlinarith [hu_nonneg, htheta_lower]
  have h64u_nonneg : 0 ≤ 64 * u := by
    nlinarith [hu_nonneg]
  have htheta_sq : (64 * u) ^ (2 : ℕ) ≤ theta ^ (2 : ℕ) :=
    (sq_le_sq₀ h64u_nonneg htheta_nonneg).2 htheta_lower
  have hu_sq_le : u ^ (2 : ℕ) ≤ (1 / 16 : ℝ) ^ (2 : ℕ) :=
    (sq_le_sq₀ hu_nonneg (by norm_num : 0 ≤ (1 / 16 : ℝ))).2 hu_le
  have hu_four_le :
      u ^ (4 : ℕ) ≤ (1 / 16 : ℝ) ^ (2 : ℕ) * u ^ (2 : ℕ) := by
    calc
      u ^ (4 : ℕ) = u ^ (2 : ℕ) * u ^ (2 : ℕ) := by ring
      _ ≤ (1 / 16 : ℝ) ^ (2 : ℕ) * u ^ (2 : ℕ) :=
        mul_le_mul_of_nonneg_right hu_sq_le (sq_nonneg u)
  nlinarith [htheta_sq, hu_four_le, sq_nonneg u]

/--
Small fourth-root arithmetic for the base-field sampler term: if the
`1/|K|` fourth-root term is below `1/32` and `theta` contains the corresponding
`128v` summand, then `v⁴ ≤ theta²/4`.
-/
theorem pow_four_le_quarter_sq_of_le_thirtysecond
    {v theta : ℝ} (hv_nonneg : 0 ≤ v) (hv_le : v ≤ 1 / 32)
    (htheta_lower : 128 * v ≤ theta) :
    v ^ (4 : ℕ) ≤ theta ^ (2 : ℕ) / 4 := by
  have htheta_nonneg : 0 ≤ theta := by
    nlinarith [hv_nonneg, htheta_lower]
  have h128v_nonneg : 0 ≤ 128 * v := by
    nlinarith [hv_nonneg]
  have htheta_sq : (128 * v) ^ (2 : ℕ) ≤ theta ^ (2 : ℕ) :=
    (sq_le_sq₀ h128v_nonneg htheta_nonneg).2 htheta_lower
  have hv_sq_le : v ^ (2 : ℕ) ≤ (1 / 32 : ℝ) ^ (2 : ℕ) :=
    (sq_le_sq₀ hv_nonneg (by norm_num : 0 ≤ (1 / 32 : ℝ))).2 hv_le
  have hv_four_le :
      v ^ (4 : ℕ) ≤ (1 / 32 : ℝ) ^ (2 : ℕ) * v ^ (2 : ℕ) := by
    calc
      v ^ (4 : ℕ) = v ^ (2 : ℕ) * v ^ (2 : ℕ) := by ring
      _ ≤ (1 / 32 : ℝ) ^ (2 : ℕ) * v ^ (2 : ℕ) :=
        mul_le_mul_of_nonneg_right hv_sq_le (sq_nonneg v)
  nlinarith [htheta_sq, hv_four_le, sq_nonneg v]

/--
Eighth-root arithmetic for the base-field sampler term: if the `1/|K|`
eighth-root term `w` is in `[0,1]` and `theta` contains the corresponding
`128 w` summand, then `w⁸ ≤ theta²/4`.

Concretely `w⁸ = w⁶·w² ≤ w²` (since `0 ≤ w ≤ 1`) and
`theta² ≥ (128 w)² = 16384 w² ≥ 4 w²`, so `w⁸ ≤ w² ≤ theta²/4`. -/
theorem pow_eight_le_quarter_sq_of_le_one
    {w theta : ℝ} (hw_nonneg : 0 ≤ w) (hw_le : w ≤ 1)
    (htheta_lower : 128 * w ≤ theta) :
    w ^ (8 : ℕ) ≤ theta ^ (2 : ℕ) / 4 := by
  have htheta_nonneg : 0 ≤ theta := by
    nlinarith [hw_nonneg, htheta_lower]
  have h128w_nonneg : 0 ≤ 128 * w := by
    nlinarith [hw_nonneg]
  have htheta_sq : (128 * w) ^ (2 : ℕ) ≤ theta ^ (2 : ℕ) :=
    (sq_le_sq₀ h128w_nonneg htheta_nonneg).2 htheta_lower
  -- `w⁸ ≤ w²` since `w⁶ ≤ 1`.
  have hw_six_le_one : w ^ (6 : ℕ) ≤ 1 := by
    calc w ^ (6 : ℕ) ≤ 1 ^ (6 : ℕ) :=
          pow_le_pow_left₀ hw_nonneg hw_le 6
      _ = 1 := by norm_num
  have hw_eight_le_sq : w ^ (8 : ℕ) ≤ w ^ (2 : ℕ) := by
    calc w ^ (8 : ℕ) = w ^ (6 : ℕ) * w ^ (2 : ℕ) := by ring
      _ ≤ 1 * w ^ (2 : ℕ) :=
          mul_le_mul_of_nonneg_right hw_six_le_one (sq_nonneg w)
      _ = w ^ (2 : ℕ) := by ring
  nlinarith [htheta_sq, hw_eight_le_sq, sq_nonneg w]

/--
Variant of `two_mul_pow_four_le_quarter_sq_of_le_sixteenth` at the paper's own coefficients:
`theta` only contains the summand `16 u`, and the hypothesis `theta ≤ 4` only gives
`u ≤ 1/4`. The bound still holds:
`2u⁴ ≤ 2·(1/16)·u² = u²/8` while `theta²/4 ≥ (16u)²/4 = 64 u²`. -/
theorem two_mul_pow_four_le_quarter_sq_of_le_quarter
    {u theta : ℝ} (hu_nonneg : 0 ≤ u) (hu_le : u ≤ 1 / 4)
    (htheta_lower : 16 * u ≤ theta) :
    2 * u ^ (4 : ℕ) ≤ theta ^ (2 : ℕ) / 4 := by
  have htheta_nonneg : 0 ≤ theta := by
    nlinarith [hu_nonneg, htheta_lower]
  have h16u_nonneg : 0 ≤ 16 * u := by nlinarith [hu_nonneg]
  have htheta_sq : (16 * u) ^ (2 : ℕ) ≤ theta ^ (2 : ℕ) :=
    (sq_le_sq₀ h16u_nonneg htheta_nonneg).2 htheta_lower
  have hu_sq_le : u ^ (2 : ℕ) ≤ (1 / 4 : ℝ) ^ (2 : ℕ) :=
    (sq_le_sq₀ hu_nonneg (by norm_num : 0 ≤ (1 / 4 : ℝ))).2 hu_le
  have hu_four_le :
      u ^ (4 : ℕ) ≤ (1 / 4 : ℝ) ^ (2 : ℕ) * u ^ (2 : ℕ) := by
    calc
      u ^ (4 : ℕ) = u ^ (2 : ℕ) * u ^ (2 : ℕ) := by ring
      _ ≤ (1 / 4 : ℝ) ^ (2 : ℕ) * u ^ (2 : ℕ) :=
        mul_le_mul_of_nonneg_right hu_sq_le (sq_nonneg u)
  nlinarith [htheta_sq, hu_four_le, sq_nonneg u]

/--
Variant of `pow_eight_le_quarter_sq_of_le_one` at the paper's own coefficients: `theta` only
contains the summand `16 w`, and `w⁸ ≤ w² ≤ 64 w² ≤ theta²/4`. -/
theorem pow_eight_le_quarter_sq_of_le_one_of_sixteen
    {w theta : ℝ} (hw_nonneg : 0 ≤ w) (hw_le : w ≤ 1)
    (htheta_lower : 16 * w ≤ theta) :
    w ^ (8 : ℕ) ≤ theta ^ (2 : ℕ) / 4 := by
  have htheta_nonneg : 0 ≤ theta := by
    nlinarith [hw_nonneg, htheta_lower]
  have h16w_nonneg : 0 ≤ 16 * w := by nlinarith [hw_nonneg]
  have htheta_sq : (16 * w) ^ (2 : ℕ) ≤ theta ^ (2 : ℕ) :=
    (sq_le_sq₀ h16w_nonneg htheta_nonneg).2 htheta_lower
  have hw_six_le_one : w ^ (6 : ℕ) ≤ 1 := by
    calc w ^ (6 : ℕ) ≤ 1 ^ (6 : ℕ) := pow_le_pow_left₀ hw_nonneg hw_le 6
      _ = 1 := by norm_num
  have hw_eight_le_sq : w ^ (8 : ℕ) ≤ w ^ (2 : ℕ) := by
    calc w ^ (8 : ℕ) = w ^ (6 : ℕ) * w ^ (2 : ℕ) := by ring
      _ ≤ 1 * w ^ (2 : ℕ) := mul_le_mul_of_nonneg_right hw_six_le_one (sq_nonneg w)
      _ = w ^ (2 : ℕ) := by ring
  nlinarith [htheta_sq, hw_eight_le_sq, sq_nonneg w]

/--
The list-decoding gap of Lemma 9.1 of MR beats the plane-density
threshold `2(k-1)d/|F| + 1/|K|`.

This is the arithmetic behind the paper's inequality
`θ_k / t > 2(k-1)d/|F| + 1/|K|` after the list size bound
`t ≤ 2 / θ_k`.
-/
theorem mrLemma9RestrictionThreshold_le_half_theta_sq
    (K F : Type*) [Fintype K] [Fintype F] (k d : ℕ) :
    mrLemma9DimensionTheta K F k d ≤ 4 →
    mrLemma9RestrictionThreshold K F k d ≤
      (mrLemma9DimensionTheta K F k d) ^ (2 : ℕ) / 2 := by
  intro htheta_le_four
  let a : ℝ := (d : ℝ) / (Fintype.card F : ℝ)
  let x : ℝ := (k : ℝ) * a
  let u : ℝ := mrFourthRoot x
  let w : ℝ := mrEighthRoot (1 / (Fintype.card K : ℝ))
  let theta : ℝ := mrLemma9DimensionTheta K F k d
  have ha_nonneg : 0 ≤ a := by
    dsimp [a]
    positivity
  have hx_nonneg : 0 ≤ x := by dsimp [x]; positivity
  have hKinv_nonneg : (0 : ℝ) ≤ 1 / (Fintype.card K : ℝ) := by positivity
  have hu_nonneg : 0 ≤ u := by
    dsimp [u]
    exact mrFourthRoot_nonneg
  have hw_nonneg : 0 ≤ w := by
    dsimp [w]
    exact mrEighthRoot_nonneg
  have hu_pow : u ^ (4 : ℕ) = x := by
    dsimp [u]
    exact mrFourthRoot_pow_four hx_nonneg
  have hw_pow : w ^ (8 : ℕ) = 1 / (Fintype.card K : ℝ) := by
    dsimp [w]
    exact mrEighthRoot_pow_eight hKinv_nonneg
  have htheta_lower_u : 16 * u ≤ theta := by
    dsimp [theta, mrLemma9DimensionTheta, mrDimensionTheta, u, w, x, a]
    nlinarith [hw_nonneg]
  have htheta_lower_w : 16 * w ≤ theta := by
    dsimp [theta, mrLemma9DimensionTheta, mrDimensionTheta, u, w, x, a]
    nlinarith [hu_nonneg]
  have hu_le : u ≤ 1 / 4 := by
    have : 16 * u ≤ 4 := htheta_lower_u.trans htheta_le_four
    nlinarith
  have hw_le : w ≤ 1 := by
    have : 16 * w ≤ 4 := htheta_lower_w.trans htheta_le_four
    nlinarith
  have hpred_le : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by
    exact_mod_cast Nat.sub_le k 1
  have hpred_mul :
      ((k - 1 : ℕ) : ℝ) * a ≤ x :=
    mul_le_mul_of_nonneg_right hpred_le ha_nonneg
  have hthreshold_le :
      mrLemma9RestrictionThreshold K F k d ≤ 2 * x + w ^ (8 : ℕ) := by
    unfold mrLemma9RestrictionThreshold
    dsimp [a, x] at hpred_mul ⊢
    rw [← hw_pow]
    nlinarith
  have hsmall :
      2 * x + w ^ (8 : ℕ) ≤ theta ^ (2 : ℕ) / 2 := by
    rw [← hu_pow]
    have hu_part :
        2 * u ^ (4 : ℕ) ≤ theta ^ (2 : ℕ) / 4 :=
      two_mul_pow_four_le_quarter_sq_of_le_quarter
        hu_nonneg hu_le htheta_lower_u
    have hw_part :
        w ^ (8 : ℕ) ≤ theta ^ (2 : ℕ) / 4 :=
      pow_eight_le_quarter_sq_of_le_one_of_sixteen
        hw_nonneg hw_le htheta_lower_w
    nlinarith [hu_part, hw_part]
  exact hthreshold_le.trans hsmall

/--
List-size form of the same Lemma 9.1 arithmetic: if the decoder-to-list step
produces a list of real size at most `2 / theta_k`, then a `theta_k` fraction
of that list dominates the plane-density threshold.
-/
theorem mrLemma9RestrictionThreshold_le_theta_div_of_list_bound
    (K F : Type*) [Fintype K] [Fintype F] (k d : ℕ) {t : ℝ}
    (htheta_le_four : mrLemma9DimensionTheta K F k d ≤ 4)
    (ht_pos : 0 < t)
    (ht_le : t ≤ 2 / mrLemma9DimensionTheta K F k d) :
    mrLemma9RestrictionThreshold K F k d ≤
      mrLemma9DimensionTheta K F k d / t := by
  let theta := mrLemma9DimensionTheta K F k d
  have htheta_nonneg : 0 ≤ theta := by
    dsimp [theta]
    exact mrLemma9DimensionTheta_nonneg K F k d
  have htwo_div_pos : 0 < 2 / theta := lt_of_lt_of_le ht_pos ht_le
  have htheta_pos : 0 < theta := by
    by_contra hnot
    have htheta_le : theta ≤ 0 := le_of_not_gt hnot
    have htheta_eq : theta = 0 := le_antisymm htheta_le htheta_nonneg
    simp [htheta_eq] at htwo_div_pos
  have ht_mul_theta_le : t * theta ≤ 2 := by
    have hmul := mul_le_mul_of_nonneg_right ht_le (le_of_lt htheta_pos)
    have hright : (2 / theta) * theta = 2 := by
      field_simp [ne_of_gt htheta_pos]
    nlinarith
  have hsq_le : theta ^ (2 : ℕ) / 2 ≤ theta / t := by
    rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) ht_pos]
    have hmul :=
      mul_le_mul_of_nonneg_left ht_mul_theta_le (le_of_lt htheta_pos)
    ring_nf at hmul ⊢
    nlinarith
  exact
    (mrLemma9RestrictionThreshold_le_half_theta_sq K F k d htheta_le_four).trans
      (by simpa [theta] using hsq_le)

/--
The Reed–Muller/Plotkin field condition of Section 6 holds at the scale `θ_k` whenever
`θ_k ≤ 4`: `2(k-1)d/|F| ≤ θ_k^2 / 4`.

This is the finite-distance condition used for the list of heavy polynomials in Lemma 6.1.
-/
theorem mrLemma9Section6PlotkinFieldBudget
    (K F : Type*) [Fintype K] [Fintype F] (k d : ℕ) :
    mrLemma9DimensionTheta K F k d ≤ 4 →
    ((2 * (k - 1) * d : ℕ) : ℝ) / (Fintype.card F : ℝ) ≤
      (mrLemma9DimensionTheta K F k d) ^ (2 : ℕ) / 4 := by
  intro htheta_le_four
  let a : ℝ := (d : ℝ) / (Fintype.card F : ℝ)
  let x : ℝ := (k : ℝ) * a
  let u : ℝ := mrFourthRoot x
  let theta : ℝ := mrLemma9DimensionTheta K F k d
  have ha_nonneg : 0 ≤ a := by
    dsimp [a]
    positivity
  have hx_nonneg : 0 ≤ x := by dsimp [x]; positivity
  have hu_nonneg : 0 ≤ u := by
    dsimp [u]
    exact mrFourthRoot_nonneg
  have hu_pow : u ^ (4 : ℕ) = x := by
    dsimp [u]
    exact mrFourthRoot_pow_four hx_nonneg
  have htheta_lower : 16 * u ≤ theta := by
    dsimp [theta, mrLemma9DimensionTheta, mrDimensionTheta, u, x, a]
    have hw_nonneg :
        0 ≤ mrEighthRoot (1 / (Fintype.card K : ℝ)) :=
      mrEighthRoot_nonneg
    nlinarith [hw_nonneg]
  have hu_le : u ≤ 1 / 4 := by
    have : 16 * u ≤ 4 := htheta_lower.trans htheta_le_four
    nlinarith
  have hpred_le : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by
    exact_mod_cast Nat.sub_le k 1
  have hpred_mul :
      ((k - 1 : ℕ) : ℝ) * a ≤ x :=
    mul_le_mul_of_nonneg_right hpred_le ha_nonneg
  have hcast :
      ((2 * (k - 1) * d : ℕ) : ℝ) / (Fintype.card F : ℝ) =
        2 * ((k - 1 : ℕ) : ℝ) * a := by
    dsimp [a]
    norm_num [Nat.cast_mul]
    ring
  rw [hcast]
  have hmain :
      2 * ((k - 1 : ℕ) : ℝ) * a ≤ theta ^ (2 : ℕ) / 4 := by
    rw [← hu_pow] at hpred_mul
    have hu_part :
        2 * u ^ (4 : ℕ) ≤ theta ^ (2 : ℕ) / 4 :=
      two_mul_pow_four_le_quarter_sq_of_le_quarter
        hu_nonneg hu_le htheta_lower
    nlinarith [hpred_mul, hu_part]
  simpa [theta] using hmain

/--
The Claim 2(k) `→` Claim 1(k+1) loss inequality of Lemma 9.1:
`(8k - 10) θ_k + 2 θ_{k+1} ≤ (8(k+1) - 16) θ_{k+1}` for `k ≥ 2`.
-/
theorem claimTwo_to_next_claimOne_mrLemma9Theta_loss_bound
    (K F : Type*) [Fintype K] [Fintype F] {k d : ℕ} (hk : 2 ≤ k) :
    (8 * (k : ℝ) - 10) * mrLemma9DimensionTheta K F k d +
        2 * mrLemma9DimensionTheta K F (k + 1) d ≤
      (8 * ((k + 1 : ℕ) : ℝ) - 16) *
        mrLemma9DimensionTheta K F (k + 1) d := by
  exact claimTwo_to_next_claimOne_loss_bound hk
    (mrLemma9DimensionTheta_le_succ K F k d)

/--
The scale `θ_m` is at most sixteen times the lower bound `mrTheorem21DeltaLowerBound` on the
error `Δ` of Theorem 21 of MR, for `m > 0`.
-/
theorem mrLemma9DimensionTheta_le_sixteen_mul_mrTheorem21DeltaLowerBound
    (K F : Type*) [Fintype K] [Fintype F] {m d : ℕ} (hm : 0 < m) :
    mrLemma9DimensionTheta K F m d ≤
      16 * mrTheorem21DeltaLowerBound K F m d := by
  have ha : 0 ≤ mrFourthRoot ((m : ℝ) * ((d : ℝ) / (Fintype.card F : ℝ))) :=
    mrFourthRoot_nonneg
  have hb : 0 ≤ mrEighthRoot (1 / (Fintype.card K : ℝ)) := mrEighthRoot_nonneg
  have hm_one : (1 : ℝ) ≤ (m : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt hm
  unfold mrLemma9DimensionTheta mrDimensionTheta mrTheorem21DeltaLowerBound
  nlinarith [ha, hb, hm_one, mul_nonneg (sub_nonneg.mpr hm_one) ha,
    mul_nonneg (sub_nonneg.mpr hm_one) hb]

/--
The full Claim 2 loss `(8m - 10) θ_m` of Lemma 9.1 is at most `16 (8m - 10)` times
`mrTheorem21DeltaLowerBound` when the ambient dimension `m` is at least two.
-/
theorem lemma9_claimTwo_loss_le_theorem21Scale
    (K F : Type*) [Fintype K] [Fintype F] {m d : ℕ} (hm : 2 ≤ m) :
    (8 * (m : ℝ) - 10) * mrLemma9DimensionTheta K F m d ≤
      (16 * (8 * (m : ℝ) - 10)) *
        mrTheorem21DeltaLowerBound K F m d := by
  have hm_pos : 0 < m := Nat.lt_of_lt_of_le (by norm_num : 0 < 2) hm
  have hcoeff_nonneg : 0 ≤ 8 * (m : ℝ) - 10 := by
    have hm_real : (2 : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast hm
    nlinarith
  have hmain :=
    mrLemma9DimensionTheta_le_sixteen_mul_mrTheorem21DeltaLowerBound
      (K := K) (F := F) (m := m) (d := d) hm_pos
  calc
    (8 * (m : ℝ) - 10) * mrLemma9DimensionTheta K F m d
        ≤ (8 * (m : ℝ) - 10) *
            (16 * mrTheorem21DeltaLowerBound K F m d) :=
          mul_le_mul_of_nonneg_left hmain hcoeff_nonneg
    _ = (16 * (8 * (m : ℝ) - 10)) *
        mrTheorem21DeltaLowerBound K F m d := by ring

/--
The full Claim 2 induction loss of Lemma 9.1 is bounded by the plane-vs-point soundness error
`mrPlanePointSoundnessConstant * Δ` (the `2^7 Δ` of the paper's statement), for `m ≥ 2`.
-/
theorem lemma9_claimTwo_loss_le_planePointSoundnessScale
    (K F : Type*) [Fintype K] [Fintype F] {m d : ℕ} (hm : 2 ≤ m) :
    (8 * (m : ℝ) - 10) * mrLemma9DimensionTheta K F m d ≤
      PCP.MRLowDegree.mrPlanePointSoundnessConstant *
        mrTheorem21DeltaLowerBound K F m d := by
  have ha : 0 ≤ mrFourthRoot ((m : ℝ) * ((d : ℝ) / (Fintype.card F : ℝ))) :=
    mrFourthRoot_nonneg
  have hb : 0 ≤ mrEighthRoot (1 / (Fintype.card K : ℝ)) := mrEighthRoot_nonneg
  have hm_real : (2 : ℝ) ≤ (m : ℝ) := by
    exact_mod_cast hm
  have hcoeffA : (8 * (m : ℝ) - 10) * 16 ≤ 128 * (m : ℝ) * 4 := by nlinarith
  have hcoeffB : (8 * (m : ℝ) - 10) * 16 ≤ 128 * (m : ℝ) * 8 := by nlinarith
  have hA := mul_le_mul_of_nonneg_right hcoeffA ha
  have hB := mul_le_mul_of_nonneg_right hcoeffB hb
  unfold mrLemma9DimensionTheta mrDimensionTheta mrTheorem21DeltaLowerBound
  unfold PCP.MRLowDegree.mrPlanePointSoundnessConstant
  nlinarith [hA, hB]

/--
The full Claim 2 induction loss *together with the extra `+ θ_m` subfield slack*
carried by `Claim1`/`Claim2` (the degenerate-direction charge in the proof of Theorem 1 of
the paper) is still bounded by the plane-vs-point `2^7·Δ` scale. The coefficient becomes
`8m-9` instead of `8m-10`, and `(8m-9)·16 ≤ 128 m` still holds (with room `144`), so the
soundness error absorbs the degenerate-direction charge.
-/
theorem lemma9_claimTwo_slack_loss_le_planePointSoundnessScale
    (K F : Type*) [Fintype K] [Fintype F] {m d : ℕ} (hm : 2 ≤ m) :
    (8 * (m : ℝ) - 10) * mrLemma9DimensionTheta K F m d +
        mrLemma9DimensionTheta K F m d ≤
      PCP.MRLowDegree.mrPlanePointSoundnessConstant *
        mrTheorem21DeltaLowerBound K F m d := by
  have ha : 0 ≤ mrFourthRoot ((m : ℝ) * ((d : ℝ) / (Fintype.card F : ℝ))) :=
    mrFourthRoot_nonneg
  have hb : 0 ≤ mrEighthRoot (1 / (Fintype.card K : ℝ)) := mrEighthRoot_nonneg
  have hm_real : (2 : ℝ) ≤ (m : ℝ) := by
    exact_mod_cast hm
  have hcoeffA : ((8 * (m : ℝ) - 10) + 1) * 16 ≤ 128 * (m : ℝ) * 4 := by nlinarith
  have hcoeffB : ((8 * (m : ℝ) - 10) + 1) * 16 ≤ 128 * (m : ℝ) * 8 := by nlinarith
  have hA := mul_le_mul_of_nonneg_right hcoeffA ha
  have hB := mul_le_mul_of_nonneg_right hcoeffB hb
  unfold mrLemma9DimensionTheta mrDimensionTheta mrTheorem21DeltaLowerBound
  unfold PCP.MRLowDegree.mrPlanePointSoundnessConstant
  nlinarith [hA, hB]

/--
The dimension-two delta lower bound is dominated by the dimension-two theta
scale: `Δ_2 = 2·(8 r_K + 4 r_F) = 16 r_K + 8 r_F ≤ 16 r_K + 16 r_F = θ_2`.

This lets the degenerate direction-pair mass (bounded by `Δ_2` via
`eventProb_manifoldDirectionPairBad_le_mrTheorem21DeltaLowerBound`) be charged to
the `θ_2` subfield slack carried by `Claim1`/`Claim2`.
-/
theorem mrTheorem21DeltaLowerBound_two_le_mrLemma9DimensionTheta
    (K F : Type*) [Fintype K] [Fintype F] {d : ℕ} :
    mrTheorem21DeltaLowerBound K F 2 d ≤ mrLemma9DimensionTheta K F 2 d := by
  unfold mrLemma9DimensionTheta mrDimensionTheta mrTheorem21DeltaLowerBound
  have hrK : 0 ≤ mrEighthRoot (1 / (Fintype.card K : ℝ)) := mrEighthRoot_nonneg
  have hrF : 0 ≤ mrFourthRoot ((2 : ℝ) * ((d : ℝ) / (Fintype.card F : ℝ))) :=
    mrFourthRoot_nonneg
  push_cast
  nlinarith [hrK, hrF]

end

end
end PCP.MRLowDegree
