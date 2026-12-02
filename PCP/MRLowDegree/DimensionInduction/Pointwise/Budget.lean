import PCP.MRLowDegree.DimensionInduction.Pointwise.FullCoverage
import PCP.MRLowDegree.Section6.DegenerateMargin

/-!
# Numeric conditions for fixed-core pointwise coverage

The numeric part of the pointwise coverage argument for the fixed-core sampler of Lemma 6.3, in
the dimension induction of Lemma 9.1 of Moshkovitz–Raz, *Sub-constant error low degree test of
almost-linear size*. `plowDimFixedCorePointwiseFullCoverage_of_pointwiseReject_or_originalGood`
(module `PCP.MRLowDegree.DimensionInduction.Pointwise.FullCoverage`) reduces pointwise coverage
with slack `δ` to the inequality that three losses sum to at most `δ`:

* the Claim 1 to Claim 2 residual `(8m - 13)θ`;
* the ordered off-diagonal overlap `|Good.offDiag| · (m d0 / |F|)`;
* the degenerate loss `plowDimSection6FixedCoreDegenerateLoss` of the fixed-core sampler.

Here `δ = mrLemma9PointwiseCoverageDelta`, the Claim 2 loss minus `θ`. The off-diagonal overlap
is at most `θ` under the field-size condition `mrLemma9PointwiseOffDiagFieldBudget`
(`m d0 / |F| ≤ θ³/4`), and when `θ ≤ 4` the degenerate loss is at most `θ` under
`plowDimSection6DegenerateMarginBudget`, which holds for `m ≥ 3`.
-/

namespace PCP.MRLowDegree
section
open DHK

open scoped BigOperators
open PCP.MRLowDegree.ReedMuller

noncomputable section

variable {K F : Type} [Field K] [Field F] [Algebra K F]
variable [Fintype F] [Fintype K] [DecidableEq F] [Fintype Fˣ]
variable {m d0 : ℕ}

omit [Field K] [Field F] [Algebra K F] [Fintype F] [Fintype K] [Fintype Fˣ] in
/-- `|Good.offDiag| ≤ |Good|²`. -/
theorem finset_offDiag_card_cast_le_card_sq {α : Type*} [DecidableEq α]
    (Good : Finset α) :
    (Good.offDiag.card : ℝ) ≤ (Good.card : ℝ) ^ (2 : ℕ) := by
  have hle : Good.card ≤ Good.card * Good.card := Nat.le_mul_self Good.card
  rw [Finset.offDiag_card]
  rw [Nat.cast_sub hle, Nat.cast_mul]
  have hnonneg : 0 ≤ (Good.card : ℝ) := by
    positivity
  nlinarith

omit [Field F] [Algebra K F] [DecidableEq F] [Fintype Fˣ] in
/--
The slack `δ` of the pointwise coverage: the Claim 2 loss `(8m − 10)θ` minus one `θ`, which is
reserved for the two sampler-deviation errors in Lemma 6.3.
-/
def mrLemma9PointwiseCoverageDelta
    (K F : Type*) [Fintype K] [Fintype F] (m d0 : ℕ) : ℝ :=
  mrLemma9Claim2Loss K F m d0 - mrLemma9DimensionTheta K F m d0

omit [Field F] [Algebra K F] [DecidableEq F] [Fintype Fˣ] in
/--
The field-size condition `(m · d0) / |F| ≤ θ³ / 4`, under which the ordered off-diagonal overlap
of a list of at most `2 / θ` polynomials is at most `θ`.
-/
def mrLemma9PointwiseOffDiagFieldBudget
    (K F : Type*) [Fintype K] [Fintype F] (m d0 : ℕ) : Prop :=
  (((m * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ)) ≤
    (mrLemma9DimensionTheta K F m d0) ^ (3 : ℕ) / 4

omit [Field F] [Algebra K F] [DecidableEq F] [Fintype Fˣ] in
/-- `mrLemma9PointwiseCoverageDelta = (8m − 13)θ + 2θ`. -/
theorem mrLemma9PointwiseCoverageDelta_eq_residual_add_two_theta
    (K F : Type*) [Fintype K] [Fintype F] (m d0 : ℕ) :
    mrLemma9PointwiseCoverageDelta K F m d0 =
      mrLemma9Claim1ToClaim2ResidualLoss K F m d0 +
        2 * mrLemma9DimensionTheta K F m d0 := by
  unfold mrLemma9PointwiseCoverageDelta mrLemma9Claim2Loss
    mrLemma9Claim1ToClaim2ResidualLoss
  ring

omit [Field F] [Algebra K F] [DecidableEq F] [Fintype Fˣ] in
/-- `mrLemma9PointwiseCoverageDelta + θ` is the Claim 2 loss. -/
theorem mrLemma9PointwiseCoverageDelta_add_theta_eq_claim2Loss
    (K F : Type*) [Fintype K] [Fintype F] (m d0 : ℕ) :
    mrLemma9PointwiseCoverageDelta K F m d0 +
        mrLemma9DimensionTheta K F m d0 =
      mrLemma9Claim2Loss K F m d0 := by
  unfold mrLemma9PointwiseCoverageDelta
  ring

/--
If `|Good| ≤ 2 / θ` and `mrLemma9PointwiseOffDiagFieldBudget` holds, then
`|Good.offDiag| · (m d0 / |F|) ≤ θ`.

The field arguments are explicit `Type*` variables, unlike the `Type` variables of the rest of
the file.
-/
theorem mrLemma9Pointwise_offDiagBudget_le_theta
    {K F : Type*} [Field K] [Field F] [Fintype K] [Fintype F] [DecidableEq F]
    {m d0 : ℕ}
    (Good : Finset (MvPolynomial (Fin m) F))
    (hcard :
      (Good.card : ℝ) ≤ 2 / mrLemma9DimensionTheta K F m d0)
    (hfield : mrLemma9PointwiseOffDiagFieldBudget K F m d0) :
    (Good.offDiag.card : ℝ) *
        (((m * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ)) ≤
      mrLemma9DimensionTheta K F m d0 := by
  let theta : ℝ := mrLemma9DimensionTheta K F m d0
  let degreeLoss : ℝ := (((m * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ))
  have htheta_pos : 0 < theta := by
    dsimp [theta]
    exact mrLemma9DimensionTheta_pos K F m d0
  have hcard' : (Good.card : ℝ) ≤ 2 / theta := by
    simpa [theta] using hcard
  have hfield' : degreeLoss ≤ theta ^ (3 : ℕ) / 4 := by
    simpa [mrLemma9PointwiseOffDiagFieldBudget, theta, degreeLoss] using hfield
  have hcard_nonneg : 0 ≤ (Good.card : ℝ) := by
    positivity
  have htwo_div_nonneg : 0 ≤ 2 / theta := by
    positivity
  have hcard_sq :
      (Good.card : ℝ) ^ (2 : ℕ) ≤ (2 / theta) ^ (2 : ℕ) :=
    (sq_le_sq₀ hcard_nonneg htwo_div_nonneg).2 hcard'
  have hoffdiag :
      (Good.offDiag.card : ℝ) ≤ (Good.card : ℝ) ^ (2 : ℕ) :=
    finset_offDiag_card_cast_le_card_sq Good
  have hdegree_nonneg : 0 ≤ degreeLoss := by
    dsimp [degreeLoss]
    positivity
  calc
    (Good.offDiag.card : ℝ) * degreeLoss
        ≤ (Good.card : ℝ) ^ (2 : ℕ) * degreeLoss :=
          mul_le_mul_of_nonneg_right hoffdiag hdegree_nonneg
    _ ≤ (2 / theta) ^ (2 : ℕ) * degreeLoss :=
          mul_le_mul_of_nonneg_right hcard_sq hdegree_nonneg
    _ ≤ (2 / theta) ^ (2 : ℕ) * (theta ^ (3 : ℕ) / 4) :=
          mul_le_mul_of_nonneg_left hfield' (sq_nonneg (2 / theta))
    _ = theta := by
          field_simp [ne_of_gt htheta_pos]
          ring

omit [Field K] [Field F] [Algebra K F] [DecidableEq F] [Fintype Fˣ] in
/--
If `θ ≤ 4` and `plowDimSection6DegenerateMarginBudget` holds (`4 · loss ≤ θ²`), then the
degenerate loss `plowDimSection6FixedCoreDegenerateLoss K F m` is at most `θ`.
-/
theorem plowDimSection6FixedCoreDegenerateLoss_le_theta_of_margin
    (htheta_le_four : mrLemma9DimensionTheta K F m d0 ≤ 4)
    (hbudget : plowDimSection6DegenerateMarginBudget K F m d0) :
    plowDimSection6FixedCoreDegenerateLoss K F m ≤
      mrLemma9DimensionTheta K F m d0 := by
  let theta : ℝ := mrLemma9DimensionTheta K F m d0
  let degLoss : ℝ := plowDimSection6FixedCoreDegenerateLoss K F m
  have htheta_nonneg : 0 ≤ theta := by
    dsimp [theta]
    exact mrLemma9DimensionTheta_nonneg K F m d0
  have hdeg_le_sq : degLoss ≤ theta ^ (2 : ℕ) / 4 := by
    dsimp [plowDimSection6DegenerateMarginBudget, theta, degLoss] at hbudget
    nlinarith
  have hsq_le : theta ^ (2 : ℕ) / 4 ≤ theta := by
    have htheta_le_four' : theta ≤ 4 := by
      simpa [theta] using htheta_le_four
    nlinarith
  exact hdeg_le_sq.trans hsq_le

omit [DecidableEq F] [Fintype Fˣ] in
/--
For `m ≥ 3` and `θ ≤ 4`, the degenerate loss is at most `θ`; the margin condition holds by
`plowDimSection6DegenerateMarginBudget_of_three_le`.
-/
theorem plowDimSection6FixedCoreDegenerateLoss_le_theta_of_three_le
    (hm : 3 ≤ m)
    (htheta_le_four : mrLemma9DimensionTheta K F m d0 ≤ 4) :
    plowDimSection6FixedCoreDegenerateLoss K F m ≤
      mrLemma9DimensionTheta K F m d0 :=
  plowDimSection6FixedCoreDegenerateLoss_le_theta_of_margin
    (K := K) (F := F) (m := m) (d0 := d0) htheta_le_four
    (plowDimSection6DegenerateMarginBudget_of_three_le
      (K := K) (F := F) (m := m) (d0 := d0) hm)

omit [Algebra K F] [Fintype Fˣ] in
/--
If `|Good| ≤ 2 / θ`, `mrLemma9PointwiseOffDiagFieldBudget` holds, and the degenerate loss is at
most `θ`, then the residual `(8m − 13)θ`, the off-diagonal overlap and the degenerate loss sum to
at most `mrLemma9PointwiseCoverageDelta`.
-/
theorem mrLemma9PointwiseCoverageBudget_le_delta
    (Good : Finset (MvPolynomial (Fin m) F))
    (hcard :
      (Good.card : ℝ) ≤ 2 / mrLemma9DimensionTheta K F m d0)
    (hfield : mrLemma9PointwiseOffDiagFieldBudget K F m d0)
    (hdeg_loss :
      plowDimSection6FixedCoreDegenerateLoss K F m ≤
        mrLemma9DimensionTheta K F m d0) :
    mrLemma9Claim1ToClaim2ResidualLoss K F m d0 +
          (Good.offDiag.card : ℝ) *
            (((m * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ)) +
        plowDimSection6FixedCoreDegenerateLoss K F m ≤
      mrLemma9PointwiseCoverageDelta K F m d0 := by
  let theta : ℝ := mrLemma9DimensionTheta K F m d0
  have hpair :
      (Good.offDiag.card : ℝ) *
          (((m * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ)) ≤ theta := by
    dsimp [theta]
    exact
      mrLemma9Pointwise_offDiagBudget_le_theta
        (K := K) (F := F) (m := m) (d0 := d0) Good hcard hfield
  have hdelta_eq :
      mrLemma9PointwiseCoverageDelta K F m d0 =
        mrLemma9Claim1ToClaim2ResidualLoss K F m d0 + 2 * theta := by
    dsimp [theta]
    exact mrLemma9PointwiseCoverageDelta_eq_residual_add_two_theta K F m d0
  have hdeg_loss' :
      plowDimSection6FixedCoreDegenerateLoss K F m ≤ theta := by
    simpa [theta] using hdeg_loss
  rw [hdelta_eq]
  nlinarith

omit [Algebra K F] [Fintype Fˣ] in
/--
The same sum bound with the degenerate loss controlled by `θ ≤ 4` and
`plowDimSection6DegenerateMarginBudget`.
-/
theorem mrLemma9PointwiseCoverageBudget_le_delta_of_fieldBudget_and_degenerateMargin
    (Good : Finset (MvPolynomial (Fin m) F))
    (hcard :
      (Good.card : ℝ) ≤ 2 / mrLemma9DimensionTheta K F m d0)
    (hfield : mrLemma9PointwiseOffDiagFieldBudget K F m d0)
    (htheta_le_four : mrLemma9DimensionTheta K F m d0 ≤ 4)
    (hdegenerate_margin : plowDimSection6DegenerateMarginBudget K F m d0) :
    mrLemma9Claim1ToClaim2ResidualLoss K F m d0 +
          (Good.offDiag.card : ℝ) *
            (((m * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ)) +
        plowDimSection6FixedCoreDegenerateLoss K F m ≤
      mrLemma9PointwiseCoverageDelta K F m d0 :=
  mrLemma9PointwiseCoverageBudget_le_delta
    (K := K) (F := F) (m := m) (d0 := d0) Good hcard hfield
    (plowDimSection6FixedCoreDegenerateLoss_le_theta_of_margin
      (K := K) (F := F) (m := m) (d0 := d0)
      htheta_le_four hdegenerate_margin)

omit [Fintype Fˣ] in
/--
The same sum bound for `m ≥ 3` and `θ ≤ 4`, with no condition on the degenerate loss.
-/
theorem mrLemma9PointwiseCoverageBudget_le_delta_of_three_le
    (Good : Finset (MvPolynomial (Fin m) F))
    (hm : 3 ≤ m)
    (hcard :
      (Good.card : ℝ) ≤ 2 / mrLemma9DimensionTheta K F m d0)
    (hfield : mrLemma9PointwiseOffDiagFieldBudget K F m d0)
    (htheta_le_four : mrLemma9DimensionTheta K F m d0 ≤ 4) :
    mrLemma9Claim1ToClaim2ResidualLoss K F m d0 +
          (Good.offDiag.card : ℝ) *
            (((m * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ)) +
        plowDimSection6FixedCoreDegenerateLoss K F m ≤
      mrLemma9PointwiseCoverageDelta K F m d0 :=
  mrLemma9PointwiseCoverageBudget_le_delta
    (K := K) (F := F) (m := m) (d0 := d0) Good hcard hfield
    (plowDimSection6FixedCoreDegenerateLoss_le_theta_of_three_le
      (K := K) (F := F) (m := m) (d0 := d0) hm htheta_le_four)

omit [Fintype Fˣ] in
/--
The fixed-core sampler has pointwise full coverage with slack `mrLemma9PointwiseCoverageDelta`,
provided `m > 0`, `m d0 / |F| < 1`, `mrLemma9PointwiseOffDiagFieldBudget` holds and the
degenerate loss is at most `θ`. The condition `m d0 / |F| < 1` is the degree condition used by
`plowDimFixedCorePointwiseFullCoverage_of_pointwiseReject_or_originalGood`.
-/
theorem plowDimFixedCorePointwiseFullCoverage_of_section6PointwiseBudget
    (hm : 0 < m)
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (c : PlanePointFixedCore F)
    (hdegree_lt_one :
      (((m * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ)) < 1)
    (hfield : mrLemma9PointwiseOffDiagFieldBudget K F m d0)
    (hdeg_loss :
      plowDimSection6FixedCoreDegenerateLoss K F m ≤
        mrLemma9DimensionTheta K F m d0) :
    plowDimFixedCorePointwiseFullCoverage
      (K := K) (F := F) (m := m) (d0 := d0) B A c
      (mrLemma9PointwiseCoverageDelta K F m d0) := by
  classical
  refine
    plowDimFixedCorePointwiseFullCoverage_of_pointwiseReject_or_originalGood
      (K := K) (F := F) (m := m) (d0 := d0)
      hm B A c hdegree_lt_one ?_
  intro Good hcard
  exact
    mrLemma9PointwiseCoverageBudget_le_delta
      (K := K) (F := F) (m := m) (d0 := d0)
      Good hcard hfield hdeg_loss

omit [Fintype Fˣ] in
/--
Pointwise full coverage with the degenerate loss controlled by `θ ≤ 4` and
`plowDimSection6DegenerateMarginBudget`.
-/
theorem plowDimFixedCorePointwiseFullCoverage_of_section6FieldBudgets
    (hm : 0 < m)
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (c : PlanePointFixedCore F)
    (hdegree_lt_one :
      (((m * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ)) < 1)
    (hfield : mrLemma9PointwiseOffDiagFieldBudget K F m d0)
    (htheta_le_four : mrLemma9DimensionTheta K F m d0 ≤ 4)
    (hdegenerate_margin : plowDimSection6DegenerateMarginBudget K F m d0) :
    plowDimFixedCorePointwiseFullCoverage
      (K := K) (F := F) (m := m) (d0 := d0) B A c
      (mrLemma9PointwiseCoverageDelta K F m d0) :=
  plowDimFixedCorePointwiseFullCoverage_of_section6PointwiseBudget
    (K := K) (F := F) (m := m) (d0 := d0)
    hm B A c hdegree_lt_one hfield
    (plowDimSection6FixedCoreDegenerateLoss_le_theta_of_margin
      (K := K) (F := F) (m := m) (d0 := d0)
      htheta_le_four hdegenerate_margin)

omit [Fintype Fˣ] in
/--
Pointwise full coverage for `m ≥ 3`, under `m d0 / |F| < 1`,
`mrLemma9PointwiseOffDiagFieldBudget` and `θ ≤ 4`.
-/
theorem plowDimFixedCorePointwiseFullCoverage_of_three_le_section6FieldBudgets
    (hm : 3 ≤ m)
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (c : PlanePointFixedCore F)
    (hdegree_lt_one :
      (((m * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ)) < 1)
    (hfield : mrLemma9PointwiseOffDiagFieldBudget K F m d0)
    (htheta_le_four : mrLemma9DimensionTheta K F m d0 ≤ 4) :
    plowDimFixedCorePointwiseFullCoverage
      (K := K) (F := F) (m := m) (d0 := d0) B A c
      (mrLemma9PointwiseCoverageDelta K F m d0) :=
  plowDimFixedCorePointwiseFullCoverage_of_section6PointwiseBudget
    (K := K) (F := F) (m := m) (d0 := d0)
    (lt_of_lt_of_le (by norm_num : 0 < 3) hm) B A c hdegree_lt_one hfield
    (plowDimSection6FixedCoreDegenerateLoss_le_theta_of_three_le
      (K := K) (F := F) (m := m) (d0 := d0) hm htheta_le_four)

end

end
end PCP.MRLowDegree
