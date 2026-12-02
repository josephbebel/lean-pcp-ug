import PCP.MRLowDegree.Section8.AgreementGap

/-!
# Section 8 numeric consolidation: `eps_le_threshold` and `section8_budget`

This file proves the two numeric inequalities used by the Section 8 going-up consolidation of
Moshkovitz–Raz, *Sub-constant error low degree test of almost-linear size*:

* `eps_le_threshold`: for every degree-bounded local decoder family and every
  admissible going-up agreement threshold `γ`,

    `eps ≤ 1/|F| − (γ − (loss + 2θ))`

  where `loss = mrLemma9GoingUpPreviousLoss K F (n+1) d0` and
  `θ = mrLemma9DimensionTheta K F (n+2) d0`.

* `section8_budget`: the strict consolidation inequality

    `(4/δPair)·(2δ/eps^2) < (γ − loss)^2 − ((δPair + 0) + badPoly)`.

## Hypotheses

As explained in `PCP.MRLowDegree.Section8.AgreementGap`, neither inequality can hold for all
admissible `γ` from a fixed numeric parameter choice alone:

* writing `g := γ − loss`, the `eps_le_threshold` right-hand side
  `1/|F| − g + 2θ` is *decreasing* in `g`, so it is tightest at the largest
  admissible `g`.  The admissibility constraint supplies only the upper bound
  `g ≤ avg := mrLemma9Section8LocalAgreementAvg …`.  Hence `eps_le_threshold`
  needs a *uniform upper bound* on the local-agreement average, together with
  `eps` chosen below `1/|F| − (that bound) + 2θ`.

* the `section8_budget` right-hand side `g^2 − ((δPair+0)+badPoly)` is
  *increasing* in `g` but tends to `−((δPair+0)+badPoly) < 0` as `g → 0⁺`,
  while the left-hand side is a fixed positive number.  Hence
  `section8_budget` needs a *lower* bound on `g`; the monotonicity step is
  `section8_budget_field_of_gap_lower_bound` in `PCP.MRLowDegree.Section8.AgreementGap`.

The structure `PlowDimFixedCoreSection8CanonicalNumericInputs` collects these two bounds
(`gapUpper`, a uniform bound `avg ≤ gapHi`, and `gapLower`, a positive lower bound `gapLo ≤ g`)
together with the parameter choices, and both inequalities are proved from it.
-/

namespace PCP.MRLowDegree
section
open DHK

noncomputable section

open scoped BigOperators
open PCP.MRLowDegree.ReedMuller

variable {K F : Type*} [Fintype K] [Field K] [Field F] [Algebra K F]
variable [Fintype F] [DecidableEq F] [Fintype Fˣ]

/-! ### Arithmetic of `eps_le_threshold` -/

/--
**Arithmetic of `eps_le_threshold`.**  If `eps ≤ invF − gapHi + 2θ` and `g ≤ gapHi`, then
`eps ≤ invF − (g − 2θ)`: the right-hand side is decreasing in `g`.

In the application `invF = 1/|F|`, `θ = mrLemma9DimensionTheta …` and `g = γ − loss`, so that
`invF − (g − 2θ) = 1/|F| − (γ − (loss + 2θ))`.
-/
theorem eps_le_threshold_arith
    {eps invF g twoTheta gapHi : ℝ}
    (hchoice : eps ≤ invF - gapHi + twoTheta)
    (hgapHi : g ≤ gapHi) :
    eps ≤ invF - (g - twoTheta) := by
  have : invF - gapHi + twoTheta ≤ invF - (g - twoTheta) := by linarith
  exact le_trans hchoice this

omit [Field K] [Field F] [Algebra K F] [DecidableEq F] [Fintype Fˣ] in
/--
**`eps_le_threshold` from a uniform agreement-gap upper bound.**  If `γ − loss ≤ gapHi`
(`hgapHi`, a bound independent of `γ`) and `eps ≤ 1/|F| − gapHi + 2θ` (`hchoice`), then
`eps ≤ 1/|F| − (γ − (loss + 2θ))`, where

* `loss = mrLemma9GoingUpPreviousLoss K F (n + 1) d0`,
* `θ    = mrLemma9DimensionTheta K F (n + 2) d0`.
-/
theorem eps_le_threshold_field_of_gap_upper_bound
    {n d0 : ℕ} {eps gapHi : ℝ}
    {γ : ℝ}
    (hchoice :
      eps ≤ 1 / (Fintype.card F : ℝ) - gapHi +
        2 * mrLemma9DimensionTheta K F (n + 2) d0)
    (hgapHi : γ - mrLemma9GoingUpPreviousLoss K F (n + 1) d0 ≤ gapHi) :
    eps ≤ 1 / (Fintype.card F : ℝ) -
      (γ -
        (mrLemma9GoingUpPreviousLoss K F (n + 1) d0 +
          2 * mrLemma9DimensionTheta K F (n + 2) d0)) := by
  have h :
      eps ≤ 1 / (Fintype.card F : ℝ) -
        ((γ - mrLemma9GoingUpPreviousLoss K F (n + 1) d0) -
          2 * mrLemma9DimensionTheta K F (n + 2) d0) :=
    eps_le_threshold_arith
      (eps := eps) (invF := 1 / (Fintype.card F : ℝ))
      (g := γ - mrLemma9GoingUpPreviousLoss K F (n + 1) d0)
      (twoTheta := 2 * mrLemma9DimensionTheta K F (n + 2) d0)
      (gapHi := gapHi) hchoice hgapHi
  -- rewrite `γ − (loss + 2θ)` as `(γ − loss) − 2θ`
  have heq :
      γ - (mrLemma9GoingUpPreviousLoss K F (n + 1) d0 +
            2 * mrLemma9DimensionTheta K F (n + 2) d0) =
        (γ - mrLemma9GoingUpPreviousLoss K F (n + 1) d0) -
          2 * mrLemma9DimensionTheta K F (n + 2) d0 := by ring
  rw [heq]
  exact h

/-! ### Numeric hypotheses

The two agreement-gap bounds needed for the `eps_le_threshold` and `section8_budget`
inequalities, with the parameter choices, collected in one structure. -/

variable {n d0 : ℕ}

/--
Numeric hypotheses for the Section 8 going-up step at a fixed core: a uniform upper bound
`gapHi` and a positive lower bound `gapLo` on the agreement gap `γ − loss`, plus the parameter
choices from which both numeric inequalities follow.

* `gapLo_pos` : the lower bound is positive.
* `gapUpper` : `avg ≤ gapHi`, where `avg = mrLemma9Section8LocalAgreementAvg …`.
* `gapLower` : `gapLo ≤ γ − loss` for every admissible `γ`.
* `eps_choice` : `eps ≤ 1/|F| − gapHi + 2θ` (parameter choice).
* `budget_threshold` : the strict threshold relation
  `(4/δPair)·(2δ/eps^2) < gapLo^2 − ((δPair+0)+badPoly)`.

`gapUpper` and `gapLower` are universally quantified over `localPolynomial`, and `gapLower`
over every `γ` with `0 < γ`, `0 < γ − loss` and `γ − loss ≤ avg`. Because `γ − loss` may be
taken arbitrarily small in that range, `gapLower` together with `gapLo_pos` forces
`avg ≤ 0` for every `localPolynomial` (when `loss ≥ 0`).
-/
structure PlowDimFixedCoreSection8CanonicalNumericInputs
    [DecidableEq (MvPolynomial (Fin (n + 2)) F)]
    (hk : 2 ≤ n + 1)
    (B : ManifoldAmbient F (n + 2) → F)
    (A : DeterministicSpacePointOracle K F (n + 2) d0)
    (c : PlanePointFixedCore F)
    (δPair eps δ gapHi gapLo : ℝ) where
  gapLo_pos : 0 < gapLo
  gapUpper :
    ∀ (localPolynomial :
        PlowDimRepresentedHyperplaneIndex K F (n + 1) →
          MvPolynomial (Fin (n + 1)) F),
      mrLemma9Section8LocalAgreementAvg
          (plowDimFixedCoreHyperplaneRestrictionData
            (K := K) (F := F) (d0 := d0) hk B A c)
          localPolynomial ≤ gapHi
  gapLower :
    ∀ (localPolynomial :
        PlowDimRepresentedHyperplaneIndex K F (n + 1) →
          MvPolynomial (Fin (n + 1)) F)
      {γ : ℝ},
        0 < γ →
          0 < γ - mrLemma9GoingUpPreviousLoss K F (n + 1) d0 →
            γ - mrLemma9GoingUpPreviousLoss K F (n + 1) d0 ≤
              mrLemma9Section8LocalAgreementAvg
                (plowDimFixedCoreHyperplaneRestrictionData
                  (K := K) (F := F) (d0 := d0) hk B A c)
                localPolynomial →
              gapLo ≤ γ - mrLemma9GoingUpPreviousLoss K F (n + 1) d0
  eps_choice :
    eps ≤ 1 / (Fintype.card F : ℝ) - gapHi +
      2 * mrLemma9DimensionTheta K F (n + 2) d0
  budget_threshold :
    (4 / δPair) * (2 * δ / eps ^ (2 : ℕ)) <
      gapLo ^ (2 : ℕ) -
        ((δPair + 0) +
          Section8.DistinctNonedge.badPolyBudget
            K F n d0)

namespace PlowDimFixedCoreSection8CanonicalNumericInputs

variable [DecidableEq (MvPolynomial (Fin (n + 2)) F)]
variable {hk : 2 ≤ n + 1}
variable {B : ManifoldAmbient F (n + 2) → F}
variable {A : DeterministicSpacePointOracle K F (n + 2) d0}
variable {c : PlanePointFixedCore F}
variable {δPair eps δ gapHi gapLo : ℝ}

/--
**`eps_le_threshold` from the numeric hypotheses.**

For every degree-bounded local decoder family and every admissible going-up
threshold `γ`, the going-up `eps_le_threshold` inequality holds.  This combines the uniform
agreement-gap upper bound (`gapUpper`, chaining `γ − loss ≤ avg ≤ gapHi`) with the parameter
choice (`eps_choice`).
-/
theorem eps_le_threshold
    (inputs :
      PlowDimFixedCoreSection8CanonicalNumericInputs
        (K := K) (F := F) (n := n) (d0 := d0) hk B A c δPair eps δ gapHi gapLo)
    (localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F (n + 1) →
        MvPolynomial (Fin (n + 1)) F)
    {γ : ℝ}
    (_hγ_pos : 0 < γ)
    (_hlower_pos : 0 < γ - mrLemma9GoingUpPreviousLoss K F (n + 1) d0)
    (hmass :
      γ - mrLemma9GoingUpPreviousLoss K F (n + 1) d0 ≤
        mrLemma9Section8LocalAgreementAvg
          (plowDimFixedCoreHyperplaneRestrictionData
            (K := K) (F := F) (d0 := d0) hk B A c)
          localPolynomial) :
    eps ≤ 1 / (Fintype.card F : ℝ) -
      (γ -
        (mrLemma9GoingUpPreviousLoss K F (n + 1) d0 +
          2 * mrLemma9DimensionTheta K F (n + 2) d0)) := by
  have hgapHi :
      γ - mrLemma9GoingUpPreviousLoss K F (n + 1) d0 ≤ gapHi :=
    le_trans hmass (inputs.gapUpper localPolynomial)
  exact eps_le_threshold_field_of_gap_upper_bound
    (K := K) (F := F) (n := n) (d0 := d0)
    (eps := eps) (gapHi := gapHi) (γ := γ)
    inputs.eps_choice hgapHi

/--
**`section8_budget` from the numeric hypotheses.**

For every degree-bounded local decoder family and every admissible going-up
threshold `γ`, the strict Section 8 consolidation inequality holds.  This combines the positive
agreement-gap lower bound (`gapLower`) with the threshold relation at `gapLo`
(`budget_threshold`), via the monotonicity step `section8_budget_field_of_gap_lower_bound`
of `PCP.MRLowDegree.Section8.AgreementGap`.
-/
theorem section8_budget
    (inputs :
      PlowDimFixedCoreSection8CanonicalNumericInputs
        (K := K) (F := F) (n := n) (d0 := d0) hk B A c δPair eps δ gapHi gapLo)
    (localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F (n + 1) →
        MvPolynomial (Fin (n + 1)) F)
    {γ : ℝ}
    (hγ_pos : 0 < γ)
    (hlower_pos : 0 < γ - mrLemma9GoingUpPreviousLoss K F (n + 1) d0)
    (hmass :
      γ - mrLemma9GoingUpPreviousLoss K F (n + 1) d0 ≤
        mrLemma9Section8LocalAgreementAvg
          (plowDimFixedCoreHyperplaneRestrictionData
            (K := K) (F := F) (d0 := d0) hk B A c)
          localPolynomial) :
    (4 / δPair) * (2 * δ / eps ^ (2 : ℕ)) <
      (γ - mrLemma9GoingUpPreviousLoss K F (n + 1) d0) ^ (2 : ℕ) -
        ((δPair + 0) +
          Section8.DistinctNonedge.badPolyBudget
            K F n d0) := by
  have hgap :
      gapLo ≤ γ - mrLemma9GoingUpPreviousLoss K F (n + 1) d0 :=
    inputs.gapLower localPolynomial hγ_pos hlower_pos hmass
  exact section8_budget_field_of_gap_lower_bound
    (K := K) (F := F) (n := n) (d0 := d0)
    (δPair := δPair) (eps := eps) (δ := δ) (L₀ := gapLo)
    inputs.gapLo_pos hgap inputs.budget_threshold

end PlowDimFixedCoreSection8CanonicalNumericInputs

end

end
end PCP.MRLowDegree
